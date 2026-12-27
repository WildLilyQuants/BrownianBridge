/-
Definitions for the incremental Brownian-bridge algorithm (notes/InitialProposal.md).

Everything is generic over three types:
* `K`, a field of scalars: the times and the coefficients computed from them
  (ℝ in practice, ℚ for `#eval` tests);
* `V`, a vector space over `K` for the values of the path and its increments. It is
  `K` itself for a single path, `Fin 8 → K` for a SIMD batch of 8 paths, and in
  Layer 4 the space of linear functionals on the vector of draws. The algorithm only adds
  and subtracts values and scales them by elements of `K`, so this is all it needs;
* `ι`, the index type of the QMC dimensions.
The Gaussian draws are abstracted as a `Noise`: Layer 2 (pathwise correctness)
holds whatever values the draws take.
-/
import Mathlib

namespace BrownianBridge

universe u v w

/-- A sub-tree of a Brownian-bridge plan. Each node has a time `T` and the index `i`
of the QMC dimension that drives it. In-order traversal is meant to give increasing
times, but Layer 2 never needs that assumption. -/
inductive Tree (K : Type u) (ι : Type v) where
  | nil : Tree K ι
  | node (l : Tree K ι) (T : K) (i : ι) (r : Tree K ι) : Tree K ι

/-- A whole plan: the root `nT` has the maximal time, so it has no right child.
Making the root a separate structure rules out a right child by construction. -/
structure Plan (K : Type u) (ι : Type v) where
  left : Tree K ι
  T : K
  i : ι

/-- The random part of each draw, a value in `V`.

Variables of this type are named `W`: they drive the Wiener process, whose values
the comments write as `W(t)`.

`i ∈ ι` is an arbitrary index that represents the "dimension index" of the random
draw.

`root T i` represents the draw for the terminal value `W(T)`.  In practice, this
draw is `√T · ξᵢ` with `ξᵢ` distributed as `N(0,1)`, so it is distributed as `N(0,T)`.

`bridge t T u i` represents the random part of `W(T)` given `W(t)` and `W(u)`, for
`t < T < u`: its deviation from the linear interpolation between `W(t)` and `W(u)`.
(The increment from time t to time T is this deviation plus the interpolated part;
see `gen` below.)  In practice, this draw is `√((T-t)(u-T)/(u-t)) · ξᵢ` with `ξᵢ`
distributed as `N(0,1)`, so it is distributed as `N(0, (T-t)(u-T)/(u-t))`, the
conditional variance of the Brownian bridge.

In Layers 2 and 3, the vector space `V` is treated entirely abstractly as a linear
space.  The algorithm and proofs only ever deal with linear combinations of elements
of `V`.  In particular, no square roots are taken — which obviously does not work
for arbitrary fields `K`; the notation above is only for exposition.  The square
roots are only required to derive distributional properties when `V` represents
random variables.

And since `V` is abstract, the only way the algorithm can conjure up non-trivial
instances of `V` is to get them from an instance of `Noise`.

The proofs for Layer 2 work by comparing the algorithm's output to be exactly equal,
as abstract vectors, to what the standard recursive Brownian-Bridge construction
(`def ref` below) would output.

On the other hand, Layer 4 (in `theorem Plan.increments_law`) verifies the
distributional properties of the output of the algorithm directly, with probability
theory, without depending on vector equality with the standard Brownian Bridge.
It takes `V` to be the dual space `StrongDual ℝ (Vec ι)` of linear functionals
on the sample points.  A functional `L` there stands for the random variable `L ξ`,
and the covariance of two such random variables is a bilinear form on the
functionals (`covarianceBilinDual`).

The dual space is the fancy, theoretical way of reasoning about the vector
of coefficients on the random variables `ξᵢ`, while not having to refer to
any random variables, or probability theory, in the purely algebraic part
of the proofs.  This same idea was fruitfully employed by Claude in Layer 1
too, when it created a program to test the algorithm, representing the path
values as *linear forms* — another term for ‘elements of the linear dual space’.
-/
structure Noise (K : Type u) (V : Type w) (ι : Type v) where
  root : K → ι → V
  bridge : K → K → K → ι → V

variable {K : Type u} {V : Type w} {ι : Type v} [Field K] [AddCommGroup V] [Module K V]

/-- Times of the sub-tree in in-order. -/
def Tree.times : Tree K ι → List K
  | .nil => []
  | .node l T _ r => l.times ++ T :: r.times

/-- Last element of a list, or `a` if the list is empty. -/
def lastD {α : Type*} : α → List α → α
  | a, [] => a
  | _, x :: xs => lastD x xs

/-- The latest time in the sub-tree, or `t` if it is empty. This is the precise
meaning of "the latest time reachable from the sub-tree" in the notes. -/
def Tree.lastTime (n : Tree K ι) (t : K) : K := lastD t n.times

def Plan.times (plan : Plan K ι) : List K := plan.left.times ++ [plan.T]

/-- Successive differences, starting from `a`: `diffs a [x₁, x₂, …] = [x₁ - a, x₂ - x₁, …]`.
Used both for values (in `V`) and for time steps (in `K`). -/
def diffs {α : Type*} [Sub α] : α → List α → List α
  | _, [] => []
  | a, x :: xs => (x - a) :: diffs x xs

/-! ### Reference: the standard recursive Brownian bridge -/

/-- `ref W n t wt u wu` lists `(time, W(time))` for the nodes of `n` in in-order, given
the bridge end-points `W(t) = wt` and `W(u) = wu`. Each node interpolates linearly
between its brackets and adds its own noise. -/
def ref (W : Noise K V ι) : Tree K ι → K → V → K → V → List (K × V)
  | .nil, _, _, _, _ => []
  | .node l T i r, t, wt, u, wu =>
    let w := wt + ((T - t) / (u - t)) • (wu - wt) + W.bridge t T u i
    ref W l t wt T w ++ (T, w) :: ref W r T w u wu

/-- The reference path at all plan times, starting from `W(0) = 0`. -/
def Plan.refPath (W : Noise K V ι) (plan : Plan K ι) : List (K × V) :=
  let w := W.root plan.T plan.i
  ref W plan.left 0 0 plan.T w ++ [(plan.T, w)]

/-! ### The proposed algorithm (alternate formulation in the notes) -/

/-- `gen W n t u y` returns the emitted increments for the nodes of `n` (in order),
together with the accumulated increment over `[t, n.lastTime t]`.
`y` is the bridge increment over `[t, u]`. -/
def gen (W : Noise K V ι) : Tree K ι → K → K → V → List V × V
  | .nil, _, _, _ => ([], 0)
  | .node l T i r, t, u, y =>
    let z := ((T - t) / (u - t)) • y + W.bridge t T u i
    let L := gen W l t T z
    let R := gen W r T u (y - z)
    (L.1 ++ (z - L.2) :: R.1, z + R.2)

/-- All emitted increments for a plan. The root is handled outside `gen`: its draw has
variance `T(nT)` and mean 0, and it has no right sub-tree. -/
def Plan.increments (W : Noise K V ι) (plan : Plan K ι) : List V :=
  let z := W.root plan.T plan.i
  let L := gen W plan.left 0 plan.T z
  L.1 ++ [z - L.2]

end BrownianBridge
