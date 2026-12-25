/-
Sanity checks: run all three constructions on ℚ with made-up "draws", and list the
axioms each theorem depends on. Lean's evaluator cannot run on ℝ, which is why the
definitions are generic over a field.
-/
import BrownianBridge.MachineStack
import BrownianBridge.Distribution

namespace BrownianBridge.Examples

open _root_.BrownianBridge.Tree in
/-- Times 1..7, root 7, a lopsided left sub-tree (not a full tree). -/
def plan : Plan ℚ ℕ :=
  { left := node (node (node nil 1 3 nil) 2 2 (node nil 3 4 nil)) 4 1
              (node nil 5 5 (node nil 6 6 nil))
    T := 7, i := 0 }

/-- Fake draws: any values work for Layer 2, so use simple rationals. Here each
value is a single number (`V = ℚ`). -/
def W : Noise ℚ ℚ ℕ :=
  { root := fun T i => T + i
    bridge := fun t T u i => (T - t) * (u - T) / (u - t) + i / 3 }

#eval plan.times                                  -- [1, 2, 3, 4, 5, 6, 7]
#eval plan.increments W
#eval diffs 0 ((plan.refPath W).map Prod.snd)     -- same list

example : plan.increments W = diffs 0 ((plan.refPath W).map Prod.snd) :=
  Plan.increments_eq W plan

-- The first formulation, as a machine. Here slots = height = 4.
#eval (plan.height, plan.slots)                   -- (4, 4)
#eval cost plan.left + 2                          -- steps to finish
#eval (stepN W 100 (init W plan)).1               -- same list again
-- Largest number of frames on the stack over the whole run (bound: 4).
#eval ((List.range 40).map fun k => (stepN W k (init W plan)).2.stack.length).max?

open _root_.BrownianBridge.Tree in
/-- A right-leaning plan: times 1..5, root 5, the left sub-tree a chain 1 → 2 → 3 → 4.
Its tree height is 5, but the machine needs only 2 slots. -/
def chain : Plan ℚ ℕ :=
  { left := node nil 1 1 (node nil 2 2 (node nil 3 3 (node nil 4 4 nil))), T := 5, i := 0 }

#eval (chain.height, chain.slots)                 -- (5, 2)
#eval (stepN W 100 (init W chain)).1
#eval chain.increments W                          -- same list

/-! A SIMD batch of two paths: each value is a pair of numbers, one per lane
(`V = Fin 2 → ℚ`). Lane 0 gets the draws of `W`, lane 1 its draws doubled. -/

/-- The batched draws. -/
def W2 : Noise ℚ (Fin 2 → ℚ) ℕ :=
  { root := fun T i => ![W.root T i, 2 * W.root T i]
    bridge := fun t T u i => ![W.bridge t T u i, 2 * W.bridge t T u i] }

/-- Show each emitted value of the batch as a pair (lane 0, lane 1). -/
def lanes (vs : List (Fin 2 → ℚ)) : List (ℚ × ℚ) := vs.map fun v => (v 0, v 1)

#eval lanes (stepN W2 100 (init W2 plan)).1       -- lane 0 is the list above, lane 1 doubles it

#print axioms Plan.increments_eq
#print axioms Plan.refPath_times
#print axioms ref_lastTime
#print axioms machine_eq_ref
#print axioms stack_length_le
#print axioms Plan.slots_le_height
#print axioms Plan.increments_map
#print axioms Plan.increments_law

/-! The hypotheses of `Plan.increments_law` can be met, so the theorem is not vacuous.
On the product space `ℝ^ι` with the product of N(0, 1) measures, the coordinates are
independent N(0, 1) draws. -/

open MeasureTheory ProbabilityTheory in
example {ι : Type} [Fintype ι] [DecidableEq ι] (plan : Plan ℝ ι)
    (hs : (0 :: plan.times).Pairwise (· < ·)) (hd : plan.dims.Nodup) :=
  plan.increments_law (P := Measure.pi fun _ : ι ↦ gaussianReal 0 1) (ξ := fun i x ↦ x i) hs hd
    (fun i ↦ ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval _ i).map_eq⟩)
    (iIndepFun_pi (X := fun _ x ↦ x) fun _ ↦ aemeasurable_id)

end BrownianBridge.Examples
