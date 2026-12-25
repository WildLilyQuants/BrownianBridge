/-
Layer 2: pathwise correctness. For every plan and every value of the draws, the
proposed algorithm emits exactly the increments of the standard recursive Brownian
bridge. No hypotheses are needed: not even ordered times or `t < u`.
-/
import BrownianBridge.Defs

namespace BrownianBridge

variable {K : Type*} {ι : Type*} [Field K]

theorem lastD_append {α : Type*} (a : α) (xs ys : List α) :
    lastD a (xs ++ ys) = lastD (lastD a xs) ys := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => exact ih x

theorem lastD_map {α β : Type*} (f : α → β) (a : α) (xs : List α) :
    lastD (f a) (xs.map f) = f (lastD a xs) := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => exact ih x

theorem diffs_append (a : K) (xs ys : List K) :
    diffs a (xs ++ ys) = diffs a xs ++ diffs (lastD a xs) ys := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => simp [diffs, lastD, ih]

/-- The reference lists exactly the sub-tree's times, in in-order. -/
theorem ref_times (W : Noise K ι) (n : Tree K ι) (t wt u wu : K) :
    (ref W n t wt u wu).map Prod.fst = n.times := by
  induction n generalizing t wt u wu with
  | nil => rfl
  | node l T i r ihl ihr => simp [ref, Tree.times, ihl, ihr]

/-- The last listed point is at the sub-tree's latest time. So the value `gen`
returns below is an increment over `[t, n.lastTime t]`. -/
theorem ref_lastTime (W : Noise K ι) (n : Tree K ι) (t wt u wu : K) :
    (lastD (t, wt) (ref W n t wt u wu)).1 = n.lastTime t := by
  rw [Tree.lastTime, ← ref_times W n t wt u wu]
  exact (lastD_map Prod.fst (t, wt) _).symm

/-- Main invariant. If `y = W(u) - W(t)` then `gen` emits the reference increments
(starting from `W(t)`) and returns `W(n.lastTime t) - W(t)`. -/
theorem gen_eq_ref (W : Noise K ι) (n : Tree K ι) (t wt u wu : K) :
    gen W n t u (wu - wt) =
      (diffs wt ((ref W n t wt u wu).map Prod.snd),
       lastD wt ((ref W n t wt u wu).map Prod.snd) - wt) := by
  induction n generalizing t wt u wu with
  | nil => simp [gen, ref, diffs, lastD]
  | node l T i r ihl ihr =>
    simp only [gen, ref]
    -- `w` is the reference value W(T) at this node.
    generalize hw : wt + (T - t) / (u - t) * (wu - wt) + W.bridge t T u i = w
    -- The algorithm's draw `z` is the bridge increment W(T) - W(t) …
    have hz : (wu - wt) * (T - t) / (u - t) + W.bridge t T u i = w - wt := by
      rw [← hw]; ring
    -- … and what it passes to the right sub-tree is W(u) - W(T).
    have hy : wu - wt - (w - wt) = wu - w := by ring
    rw [hz, hy, ihl, ihr]
    simp only [List.map_append, List.map_cons, diffs_append, diffs, lastD_append, lastD]
    refine Prod.ext ?_ ?_
    · simp
    · simp only; ring

/-- **Layer 2.** The plan's emitted increments are the successive differences of the
reference Brownian-bridge path, starting from `W(0) = 0`. -/
theorem Plan.increments_eq (W : Noise K ι) (plan : Plan K ι) :
    plan.increments W = diffs 0 ((plan.refPath W).map Prod.snd) := by
  have h := gen_eq_ref W plan.left 0 0 plan.T (W.root plan.T plan.i)
  rw [sub_zero] at h
  simp only [Plan.increments, Plan.refPath, h, List.map_append, diffs_append]
  simp [diffs]

/-- …and the reference path visits the plan's times in in-order. -/
theorem Plan.refPath_times (W : Noise K ι) (plan : Plan K ι) :
    (plan.refPath W).map Prod.fst = plan.times := by
  simp [Plan.refPath, Plan.times, ref_times]

end BrownianBridge
