# Incremental Brownian bridge: a machine-checked proof

This repository is a small case study in using AI-assisted formal methods to
govern quant-library code. The algorithm is an *incremental* Brownian-bridge
construction. Like the usual recursive bridge, it lets the lowest quasi-random
(QMC) dimensions drive the most important points of the path. Unlike it, it emits
the path's increments forward in time, as a random-walk simulation would. It only
keeps one stored value per frame of its call stack, which is at most the depth of
the plan's tree. The algorithm and its background are in
[notes/InitialProposal.md](notes/InitialProposal.md).

The proofs are written in [Lean 4](https://lean-lang.org/) with the
[Mathlib](https://github.com/leanprover-community/mathlib4) library. Lean checks
every step of every proof. A proof that builds is correct, whether it was written
by a person or by an AI.

## What is proved

| Theorem | File | In plain terms |
|---|---|---|
| `Plan.increments_eq` | `Pathwise.lean` | The algorithm (the notes' alternate formulation) emits exactly the increments of the standard recursive Brownian bridge, for every plan and every value of the normal draws. |
| `gen_eq_ref` | `Pathwise.lean` | The invariant behind it: a call on a sub-tree returns `W(lastTime) − W(t)`, where `Tree.lastTime` makes "the latest time reachable from the sub-tree" precise. |
| `machine_eq_ref` | `MachineCorrect.lean` | The notes' first formulation, written as production code would run it, emits the same increments. It uses an explicit stack, the right call as a tail call, emits as coroutine yields, and a `Z` array of `plan.slots` values. |
| `stack_length_le` | `MachineStack.lean` | During the whole run the stack never holds more than `plan.slots` frames. |
| `Plan.slots_le_height` | `MachineCorrect.lean` | `plan.slots` is at most the tree height, and smaller for right-leaning trees. |
| `gen_map`, `Plan.increments_map` | `Pathwise.lean` | Applying a linear map to the draws applies it to the increments. For a SIMD batch, taking one lane is such a map, so each lane of a batched run is exactly the scalar run on that lane's draws. |
| `Plan.increments_law` | `Distribution.lean` | If the times increase from 0, each node has its own QMC dimension, and the draws ξᵢ are independent N(0, 1), then the emitted increments are independent and the one over `[s, s']` is N(0, s' − s): the law of a Wiener process's increments. |

The pathwise theorems need **no hypotheses**: neither sorted times nor `t < u`.
The bookkeeping is exact algebra, so it is correct whatever numbers it is given.
The ordering assumptions only matter for the *distribution* of the increments
(Layer 4 below), and that theorem states them as hypotheses.

## Trust boundary

You do not need to read the proofs to trust the results, but you do need to check
that the theorems say what you mean. A human must review:

- **`ref`** (`Defs.lean`): the definition of the standard recursive Brownian
  bridge. It is the specification.
- **`step` and `init`** (`Machine.lean`): the model of the production algorithm.
  The proofs are about this model, not about any C++ code.
- **`Noise`** (`Defs.lean`): the draws enter as `root T i = √T·ξᵢ` and
  `bridge t T u i = √((T−t)(u−T)/(u−t))·ξᵢ`. The proofs hold for *any* values of
  these functions, so they also hold for these. Layer 4 is about this particular
  noise, `stdNoise` in `Distribution.lean`.
- **The hypotheses of `Plan.increments_law`**: the times are strictly increasing
  from 0, the QMC dimensions are distinct, and the ξᵢ are independent with law
  `gaussianReal 0 1`. Mathlib's definitions of these terms are trusted.
- **The statements of the theorems in the table above.**

Everything else is checked by Lean. `Examples.lean` prints `#print axioms` for
each main theorem. Each one depends only on Lean's three standard axioms
(`propext`, `Classical.choice`, `Quot.sound`). No `sorry`, the placeholder for an
unproved step, appears anywhere. `Examples.lean` also checks that the hypotheses of
`Plan.increments_law` can be met (on the product space with N(0, 1) coordinates), so
the theorem is not vacuously true.

## Layers of assurance

The layers are numbered in the order this project tackled them, from the cheapest
check to the deepest proof. The approach applies to similar problems: a numerical
algorithm with a known mathematical specification and a performance-tuned
implementation. Not every layer is needed. For governance of this algorithm,
Layers 1–3 are enough.

| Layer | Claim | Tool | Status |
|---|---|---|---|
| 1. Bounded exhaustive testing | The algorithm is correct for every tree shape up to n nodes. | A script with exact arithmetic, or CBMC | **Done** for all 6,918 shapes with up to 10 nodes (`scratch/check_shapes.py`). It checks the path, the covariance and the slot usage. It is quick to write, a fast sanity check before any proof, and later catches regressions. |
| 2. Pathwise | For every tree, the emitted increments are the differences of the standard bridge path. | Lean 4 + Mathlib | **Done** (`Pathwise.lean`). |
| 3. Algorithm | The slot-array implementation (the notes' first formulation) agrees with the specification, and its stack stays within its bound. | Lean model (done); Why3 or Frama-C/WP for real C code | **Done for a Lean model** (`Machine*.lean`). The C++/SIMD code itself is not verified. |
| 4. Distribution | With sorted times and independent N(0,1) draws, the increments are independent N(0, Δt). | Lean 4 + Mathlib (probability) | **Done** (`Distribution.lean`). Each increment is a fixed linear functional of the vector of draws. The proof shows these functionals are orthogonal for the covariance form of the draws' law, with variances Δt, then uses Mathlib's theorem that uncorrelated jointly Gaussian variables are independent. |
| 5. Floating point | A bound on the drift between the sum of the increments and `W(T)`. | Gappa, or a written bound | Not done. Each `Z(p) ← Z(p) − Z(n)` adds a rounding error, roughly depth × machine epsilon in total. |
| 6. Each plan at run time | The schedule built for a particular set of dates is correct. | A small trusted checker (translation validation) | A point for discussion only, not planned. The tree is built at run time from input data, such as a trade's dates, so a checker would have to run in production on every new plan. The idea: compile the plan into a flat list of operations (read slot, write slot, coefficient, σ, emit), and certify each list with a checker of a few hundred lines. Only the checker would need trusting, not the planner. |

## For readers who do not know Lean

This human author did not know Lean either when he started this project.

However, if you have a passing familiarity with functional programming languages,
and symbolic logic, reading definitions written in Lean may be quite manageable.
The syntax looks like Haskell, with recursive definitions and heavy use of
pattern matching.

The proofs of the theorems are more difficult for the human reader, but their
statements, at least in this repository, are not much harder than the definitions.

In any case, this human author has extensively annotated the definitions
and theorems (with AI's help), so they can be understood without even going
through one line of Lean's proof syntax.

The verifications in Layers 2 and 3 employ techniques commonly seen in
mathematically formal treatments of algorithms and programming languages.

The verifications in Layer 4 rely on abstract vector spaces (in the style of
Paul Halmos' foundational work, *Finite-Dimensional Vector Spaces*), and
measure-based probability theory (based on the well-known axiomatization
by Kolmogorov).  Lean's Mathlib supplies the framework and basic facts needed.

## How the algorithm is formalised

- **Scalars and values.** Every definition works over any field `K` of scalars,
  used for the times and for the coefficients computed from them. The values of the
  path, its increments and the `Z` slots live in a vector space `V` over `K`. The
  algorithm only adds and subtracts values and scales them by scalars, so that is
  all it needs.
  - `V = K` is a single path.
  - `V = Fin 8 → K` is a SIMD batch of 8 paths. Every operation acts lane by lane.
  - In Layer 4, `V` is the dual space of ℝ^ι, the linear functionals on the vector
    of draws, so running the algorithm computes each increment as a functional of
    the draws. 

  The dual space for Layer 4 is the theoretical framework for reasoning about,
  and calculating with, the vectors of coefficients on the draws.  The framework
  remains rigorous while not having to invoke any probability theory in the
  in the purely algebraic part of the proofs.  The same idea already occurs in
  Layer 1: the Python program there represents the path values as *linear forms*,
  a.k.a. ‘elements of the linear dual space’.

  The proofs are over ℝ in effect, but Lean cannot run code on ℝ, so
  `Examples.lean` runs all three constructions on ℚ and checks they agree, both
  for single paths and for a batch of two.
- **The tree.** `Tree` is either empty or a node with a left sub-tree, a time
  `T`, a QMC dimension index `i` and a right sub-tree. A `Plan` is the root with
  its left sub-tree only, so a root with a right child cannot even be written.
- **The draws.** `Noise` abstracts the random part of each draw, so the pathwise
  proofs need neither square roots nor probability theory.
- **The machine** (`Machine.lean`):
  - A frame holds only what the node pointer gives: `T(n)` and `R(n)`.
  - A frame's `Z` slot is its position on the stack, i.e. the number of frames
    below it. So the parent `p` of a running call is always the top frame, and a
    popped frame's slot is reused by the right child's tail call. Live values are
    always in slots `0 .. len−1`, with no leftover values in between.
  - `Z` has type `Fin plan.slots → V`, an array of exactly `plan.slots` values.
    The correctness proof uses that size, so it also proves that this much
    storage is enough.
- **Division by zero.** In Lean `x / 0 = 0`. This is harmless here: both sides of
  each identity contain the same expressions, so no proof needs to assume
  nonzero denominators.

## Building

The project needs `elan`, the Lean version manager. It installs the Lean version
pinned in `lean-toolchain` (v4.37.1) on first use.

```sh
lake exe cache get   # download precompiled Mathlib (a few GB; from github.com and cache.mathlib.org)
lake build           # check all proofs (seconds once Mathlib is cached)
```

`lake build` prints the `#eval` and `#print axioms` output of `Examples.lean`.
Mathlib uses Lean's new module system, and our files do not. Lake would warn
about this on every file that imports Mathlib, so `lakefile.toml` turns the warning
off with `allowNonModules = true`. (Lake caches each file's build log and replays
it while the file is unchanged. A warning from an earlier build can therefore
reappear after a settings change, until `.lake/build` is deleted.)

The `lakefile.toml` turns off Lean's `autoImplicit` option. With it on, a
misspelled name silently becomes a new variable, which is not a safe default for
proofs.

## Files

| File | Contents |
|---|---|
| `notes/InitialProposal.md` | The algorithm, its background, and both formulations in pseudo-code. |
| `BrownianBridge/Defs.lean` | `Tree`, `Plan`, `Noise`, the reference bridge `ref`, and the alternate formulation `gen`. |
| `BrownianBridge/Pathwise.lean` | Layer 2: `gen` and `ref` agree. |
| `BrownianBridge/Machine.lean` | Layer 3: the first formulation as a stack machine with a slot array. |
| `BrownianBridge/MachineCorrect.lean` | The machine agrees with `gen`, and `plan.slots ≤ plan.height`. |
| `BrownianBridge/MachineStack.lean` | The stack bound. |
| `BrownianBridge/Distribution.lean` | Layer 4: the increments are independent N(0, Δt). |
| `BrownianBridge/Examples.lean` | Runs everything on ℚ, including a batch of two paths, and lists the axioms used. |
| `scratch/check_shapes.py` | Layer 1: the exhaustive exact-arithmetic check over small trees. |

## Open points in the write-up

- **QMC dimensions.** Each node draws from its own QMC dimension `i`. Assigning
  dimensions by importance (usually breadth-first) is the reason to use a bridge.
  The memory saving then holds end to end only if the generator can produce any
  one dimension for a batch of paths on demand. Sobol can, because each
  coordinate is an XOR of that dimension's direction numbers.
- **Floating-point drift** (Layer 5 above).

