/-
Layer 2: pathwise correctness. For every plan and every value of the draws, the
proposed algorithm emits exactly the increments of the standard recursive Brownian
bridge. No hypotheses are needed: not even ordered times or `t < u`.
-/
import BrownianBridge.Defs

namespace BrownianBridge

variable {K : Type*} {V : Type*} {ι : Type*} [Field K] [AddCommGroup V] [Module K V]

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

theorem diffs_append {α : Type*} [Sub α] (a : α) (xs ys : List α) :
    diffs a (xs ++ ys) = diffs a xs ++ diffs (lastD a xs) ys := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => simp [diffs, lastD, ih]

/-- The reference lists exactly the sub-tree's times, in in-order. -/
theorem ref_times (W : Noise K V ι) (n : Tree K ι) (t : K) (wt : V) (u : K) (wu : V) :
    (ref W n t wt u wu).map Prod.fst = n.times := by
  induction n generalizing t wt u wu with
  | nil => rfl
  | node l T i r ihl ihr => simp [ref, Tree.times, ihl, ihr]

/-- The last listed point is at the sub-tree's latest time. So the value `gen`
returns below is an increment over `[t, n.lastTime t]`. -/
theorem ref_lastTime (W : Noise K V ι) (n : Tree K ι) (t : K) (wt : V) (u : K) (wu : V) :
    (lastD (t, wt) (ref W n t wt u wu)).1 = n.lastTime t := by
  rw [Tree.lastTime, ← ref_times W n t wt u wu]
  exact (lastD_map Prod.fst (t, wt) _).symm

/-- Main invariant. If `y = W(u) - W(t)` then `gen` emits the reference increments
(starting from `W(t)`) and returns `W(n.lastTime t) - W(t)`. -/
theorem gen_eq_ref (W : Noise K V ι) (n : Tree K ι) (t : K) (wt : V) (u : K) (wu : V) :
    gen W n t u (wu - wt) =
      (diffs wt ((ref W n t wt u wu).map Prod.snd),
       lastD wt ((ref W n t wt u wu).map Prod.snd) - wt) := by
  induction n generalizing t wt u wu with
  | nil => simp [gen, ref, diffs, lastD]
  | node l T i r ihl ihr =>
    simp only [gen, ref]
    -- `w` is the reference value W(T) at this node.
    generalize hw : wt + ((T - t) / (u - t)) • (wu - wt) + W.bridge t T u i = w
    -- The algorithm's draw `z` is the bridge increment W(T) - W(t) …
    have hz : ((T - t) / (u - t)) • (wu - wt) + W.bridge t T u i = w - wt := by
      rw [← hw]; abel
    -- … and what it passes to the right sub-tree is W(u) - W(T).
    have hy : wu - wt - (w - wt) = wu - w := by abel
    rw [hz, hy, ihl, ihr]
    simp only [List.map_append, List.map_cons, diffs_append, diffs, lastD_append, lastD]
    refine Prod.ext ?_ ?_
    · simp
    · simp only; abel

/-- **Layer 2.** The plan's emitted increments are the successive differences of the
reference Brownian-bridge path, starting from `W(0) = 0`. -/
theorem Plan.increments_eq (W : Noise K V ι) (plan : Plan K ι) :
    plan.increments W = diffs 0 ((plan.refPath W).map Prod.snd) := by
  have h := gen_eq_ref W plan.left 0 0 plan.T (W.root plan.T plan.i)
  rw [sub_zero] at h
  simp only [Plan.increments, Plan.refPath, h, List.map_append, diffs_append]
  simp [diffs]

/-- …and the reference path visits the plan's times in in-order. -/
theorem Plan.refPath_times (W : Noise K V ι) (plan : Plan K ι) :
    (plan.refPath W).map Prod.fst = plan.times := by
  simp [Plan.refPath, Plan.times, ref_times]

/-! ### Linear maps

The algorithm only adds, subtracts and scales values, so applying a linear map to
its draws and inputs is the same as applying it to its outputs. For a SIMD batch
(`V = Fin 8 → K`), taking one lane is a linear map: so each lane of a batched run
is exactly the scalar run on that lane's draws. Layer 4 uses this with the map
"dot product with the draws", from coefficient vectors to numbers. -/

/-- Apply a linear map to every draw. -/
def Noise.map {V' : Type*} [AddCommGroup V'] [Module K V'] (f : V →ₗ[K] V')
    (W : Noise K V ι) : Noise K V' ι where
  root T i := f (W.root T i)
  bridge t T u i := f (W.bridge t T u i)

theorem gen_map {V' : Type*} [AddCommGroup V'] [Module K V'] (f : V →ₗ[K] V')
    (W : Noise K V ι) (n : Tree K ι) (t u : K) (y : V) :
    gen (W.map f) n t u (f y) = ((gen W n t u y).1.map f, f (gen W n t u y).2) := by
  induction n generalizing t u y with
  | nil => simp [gen]
  | node l T i r ihl ihr =>
    simp only [gen]
    rw [show (W.map f).bridge t T u i = f (W.bridge t T u i) from rfl,
      ← map_smul, ← map_add, ihl, ← map_sub f y, ihr]
    simp

theorem Plan.increments_map {V' : Type*} [AddCommGroup V'] [Module K V'] (f : V →ₗ[K] V')
    (W : Noise K V ι) (plan : Plan K ι) :
    plan.increments (W.map f) = (plan.increments W).map f := by
  simp only [Plan.increments]
  rw [show (W.map f).root plan.T plan.i = f (W.root plan.T plan.i) from rfl, gen_map]
  simp

end BrownianBridge
