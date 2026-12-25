/-
Memory bound for the stack of activation records: at most `plan.slots` frames,
the same as the number of `Z` slots (and at most the plan's tree height).
It holds because the right call is a tail call: a frame only stays on the stack
while its left sub-tree runs.
-/
import BrownianBridge.MachineCorrect

namespace BrownianBridge

variable {K : Type*} {V : Type*} {ι : Type*} {H : ℕ}

/-- Every frame fits in `H` slots. A frame with `k` frames below it owns slot `k`;
once popped, its right sub-tree runs with those same `k` frames below it. -/
def FramesFit (H : ℕ) : List (Frame K ι) → Prop
  | [] => True
  | f :: fs => fs.length < H ∧ fs.length + f.r.slots ≤ H ∧ FramesFit H fs

/-- Invariant of every reachable state, for a machine with `H` slots. -/
def Inv (H : ℕ) (s : State K V ι H) : Prop :=
  FramesFit H s.stack ∧
  match s.ctrl with
  | .call n _ => s.stack.length + n.slots ≤ H
  | .ret => True

theorem Inv.length_le {s : State K V ι H} (h : Inv H s) : s.stack.length ≤ H := by
  rcases s with ⟨Z, c, stk⟩
  cases c with
  | call n t => have := h.2; simp only at this ⊢; omega
  | ret =>
    cases stk with
    | nil => simp
    | cons f fs => have := h.1.1; simp only [List.length_cons]; omega

variable [Field K] [AddCommGroup V] [Module K V]

theorem step_inv (W : Noise K V ι) {s s' : State K V ι H} {e : Option V}
    (hs : Inv H s) (h : step W s = some (e, s')) : Inv H s' := by
  rcases s with ⟨Z, c, stk⟩
  obtain ⟨hf, hc⟩ := hs
  cases c with
  | call n t =>
    cases n with
    | nil =>
      simp only [step, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨hf, trivial⟩
    | node l T i r =>
      cases stk with
      | nil => simp [step] at h
      | cons p stk =>
        simp only [step, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        simp only [List.length_cons, Tree.slots] at hc
        exact ⟨⟨by simp; omega, by simp; omega, hf⟩, by simp; omega⟩
  | ret =>
    cases stk with
    | nil => simp [step] at h
    | cons f stk =>
      simp only [step, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨hf.2.2, hf.2.1⟩

theorem stepN_inv (W : Noise K V ι) (k : ℕ) :
    ∀ s : State K V ι H, Inv H s → Inv H (stepN W k s).2 := by
  induction k with
  | zero => intro s hs; exact hs
  | succ k ih =>
    intro s hs
    cases h : step W s with
    | none => simp [stepN, h, hs]
    | some res => obtain ⟨e, s'⟩ := res; simpa [stepN, h] using ih s' (step_inv W hs h)

omit [Module K V] in
theorem init_inv (W : Noise K V ι) (plan : Plan K ι) : Inv plan.slots (init W plan) := by
  refine ⟨⟨by simp [Plan.slots], by simp [Tree.slots], trivial⟩, ?_⟩
  show 1 + plan.left.slots ≤ plan.left.slots + 1
  omega

/-- **Stack bound.** At every point of the run, the machine holds at most
`plan.slots` activation records. -/
theorem stack_length_le (W : Noise K V ι) (plan : Plan K ι) (k : ℕ) :
    (stepN W k (init W plan)).2.stack.length ≤ plan.slots :=
  (stepN_inv W k _ (init_inv W plan)).length_le

end BrownianBridge
