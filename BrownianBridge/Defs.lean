/-
Definitions for the incremental Brownian-bridge algorithm (notes/InitialProposal.md).

Everything is generic over a field `K` (ℝ in practice, ℚ for `#eval` tests) and an
index type `ι` for QMC dimensions. The Gaussian draws are abstracted as a `Noise`:
Layer 2 (pathwise correctness) holds whatever values the draws take.
-/
import Mathlib

namespace BrownianBridge

universe u v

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

/-- The random part of each draw.
`root T i` is `√T · ξᵢ`; `bridge t T u i` is `√((T-t)(u-T)/(u-t)) · ξᵢ`.
Variables of this type are named `W`: they drive the Wiener process, whose values
the comments write as `W(t)`. -/
structure Noise (K : Type u) (ι : Type v) where
  root : K → ι → K
  bridge : K → K → K → ι → K

variable {K : Type u} {ι : Type v} [Field K]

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

/-- Successive differences, starting from `a`: `diffs a [x₁, x₂, …] = [x₁ - a, x₂ - x₁, …]`. -/
def diffs : K → List K → List K
  | _, [] => []
  | a, x :: xs => (x - a) :: diffs x xs

/-! ### Reference: the standard recursive Brownian bridge -/

/-- `ref W n t wt u wu` lists `(time, W(time))` for the nodes of `n` in in-order, given
the bridge end-points `W(t) = wt` and `W(u) = wu`. Each node interpolates linearly
between its brackets and adds its own noise. -/
def ref (W : Noise K ι) : Tree K ι → K → K → K → K → List (K × K)
  | .nil, _, _, _, _ => []
  | .node l T i r, t, wt, u, wu =>
    let w := wt + (T - t) / (u - t) * (wu - wt) + W.bridge t T u i
    ref W l t wt T w ++ (T, w) :: ref W r T w u wu

/-- The reference path at all plan times, starting from `W(0) = 0`. -/
def Plan.refPath (W : Noise K ι) (plan : Plan K ι) : List (K × K) :=
  let w := W.root plan.T plan.i
  ref W plan.left 0 0 plan.T w ++ [(plan.T, w)]

/-! ### The proposed algorithm (alternate formulation in the notes) -/

/-- `gen W n t u y` returns the emitted increments for the nodes of `n` (in order),
together with the accumulated increment over `[t, n.lastTime t]`.
`y` is the bridge increment over `[t, u]`. -/
def gen (W : Noise K ι) : Tree K ι → K → K → K → List K × K
  | .nil, _, _, _ => ([], 0)
  | .node l T i r, t, u, y =>
    let z := y * (T - t) / (u - t) + W.bridge t T u i
    let L := gen W l t T z
    let R := gen W r T u (y - z)
    (L.1 ++ (z - L.2) :: R.1, z + R.2)

/-- All emitted increments for a plan. The root is handled outside `gen`: its draw has
variance `T(nT)` and mean 0, and it has no right sub-tree. -/
def Plan.increments (W : Noise K ι) (plan : Plan K ι) : List K :=
  let z := W.root plan.T plan.i
  let L := gen W plan.left 0 plan.T z
  L.1 ++ [z - L.2]

end BrownianBridge
