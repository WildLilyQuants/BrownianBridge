/-
Sanity checks: run both constructions on ℚ with made-up "draws", and list the
axioms each theorem depends on. Lean's evaluator cannot run on ℝ, which is why the
definitions are generic over a field.
-/
import BrownianBridge.Pathwise

namespace BrownianBridge.Examples

open _root_.BrownianBridge.Tree in
/-- Times 1..7, root 7, a lopsided left sub-tree (not a full tree). -/
def plan : Plan ℚ ℕ :=
  { left := node (node (node nil 1 3 nil) 2 2 (node nil 3 4 nil)) 4 1
              (node nil 5 5 (node nil 6 6 nil))
    T := 7, i := 0 }

/-- Fake draws: any values work for Layer 1, so use simple rationals. -/
def N : Noise ℚ ℕ :=
  { root := fun T i => T + i
    bridge := fun t T u i => (T - t) * (u - T) / (u - t) + i / 3 }

#eval plan.times                                  -- [1, 2, 3, 4, 5, 6, 7]
#eval plan.increments N
#eval diffs 0 ((plan.refPath N).map Prod.snd)     -- same list

example : plan.increments N = diffs 0 ((plan.refPath N).map Prod.snd) :=
  Plan.increments_eq N plan

#print axioms Plan.increments_eq
#print axioms Plan.refPath_times
#print axioms ref_lastTime

end BrownianBridge.Examples
