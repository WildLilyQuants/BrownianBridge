/-
Memory bound for the stack of activation records. Together with `Z` having type
`Fin plan.height → K`, this shows the machine's storage is O(plan height).
It holds because the right call is a tail call: a frame only waits on its left
sub-tree, so the frames on the stack have strictly decreasing depths.
-/
import BrownianBridge.MachineCorrect

namespace BrownianBridge

variable {K : Type*} {ι : Type*} {H : ℕ}

/-- Frame depths are strictly decreasing from the top of the stack, all below `b`. -/
def Desc : ℕ → List (Frame K ι) → Prop
  | _, [] => True
  | b, f :: fs => f.d < b ∧ Desc f.d fs

theorem Desc.mono {b c : ℕ} (hbc : b ≤ c) : ∀ {fs : List (Frame K ι)}, Desc b fs → Desc c fs
  | [], _ => trivial
  | _ :: _, ⟨h, hs⟩ => ⟨by omega, hs⟩

theorem Desc.length_le : ∀ {b : ℕ} {fs : List (Frame K ι)}, Desc b fs → fs.length ≤ b
  | _, [], _ => Nat.zero_le _
  | _, _ :: _, ⟨h, hs⟩ => by have := hs.length_le; simp; omega

/-- Invariant of every reachable state, for a machine with `H` slots. -/
def Inv (H : ℕ) (s : State K ι H) : Prop :=
  (match s.ctrl with
   | .call n d _ _ _ => d + n.height ≤ H ∧ Desc d s.stack
   | .ret => Desc H s.stack) ∧
  ∀ f ∈ s.stack, f.d + 1 + f.r.height ≤ H

theorem Inv.length_le {s : State K ι H} (h : Inv H s) : s.stack.length ≤ H := by
  rcases s with ⟨Z, c, stk⟩
  cases c with
  | call n d t pT pd => have h1 := h.1.1; have h2 := h.1.2.length_le; simp only at h1 h2 ⊢; omega
  | ret => exact h.1.length_le

variable [Field K]

theorem step_inv (N : Noise K ι) {s s' : State K ι H} {e : Option K}
    (hs : Inv H s) (h : step N s = some (e, s')) : Inv H s' := by
  rcases s with ⟨Z, c, stk⟩
  obtain ⟨hc, hf⟩ := hs
  cases c with
  | call n d t pT pd =>
    cases n with
    | nil =>
      simp only [step, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨hc.2.mono (by simp only [Tree.height] at hc; omega), hf⟩
    | node l T i r =>
      simp only [step, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      simp only [Tree.height] at hc
      refine ⟨⟨by omega, Nat.lt_succ_self d, hc.2⟩, ?_⟩
      intro f hfm
      simp only [List.mem_cons] at hfm
      rcases hfm with rfl | hfm
      · show d + 1 + r.height ≤ H; omega
      · exact hf f hfm
  | ret =>
    cases stk with
    | nil => simp [step] at h
    | cons f stk =>
      simp only [step, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨⟨hf f (by simp), hc.2.mono (by omega)⟩, fun g hg => hf g (by simp [hg])⟩

theorem stepN_inv (N : Noise K ι) (k : ℕ) :
    ∀ s : State K ι H, Inv H s → Inv H (stepN N k s).2 := by
  induction k with
  | zero => intro s hs; exact hs
  | succ k ih =>
    intro s hs
    cases h : step N s with
    | none => simp [stepN, h, hs]
    | some res => obtain ⟨e, s'⟩ := res; simpa [stepN, h] using ih s' (step_inv N hs h)

theorem init_inv (N : Noise K ι) (plan : Plan K ι) : Inv plan.height (init N plan) := by
  refine ⟨?_, ?_⟩
  · show 1 + plan.left.height ≤ plan.left.height + 1 ∧ Desc 1 [⟨plan.T, .nil, 0, plan.T, 0⟩]
    exact ⟨by omega, by simp [Desc]⟩
  intro f hf
  simp only [init, List.mem_singleton] at hf
  subst hf
  simp [Tree.height, Plan.height]

/-- **Stack bound.** At every point of the run, the machine holds at most
`plan.height` activation records. -/
theorem stack_length_le (N : Noise K ι) (plan : Plan K ι) (k : ℕ) :
    (stepN N k (init N plan)).2.stack.length ≤ plan.height :=
  (stepN_inv N k _ (init_inv N plan)).length_le

end BrownianBridge
