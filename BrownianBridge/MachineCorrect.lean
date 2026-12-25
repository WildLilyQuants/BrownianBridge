/-
The machine in Machine.lean emits the same increments as `gen` (and hence, by
Pathwise.lean, as the reference Brownian bridge), using only `Plan.height` slots.
-/
import BrownianBridge.Machine
import BrownianBridge.Pathwise

namespace BrownianBridge

variable {K : Type*} {ι : Type*} [Field K] {H : ℕ}

/-! ### Slot lemmas -/

theorem rd_wr_self (Z : Fin H → K) {j : ℕ} (hj : j < H) (x : K) : rd (wr Z j x) j = x := by
  simp [rd, wr, hj]

theorem rd_wr_ne (Z : Fin H → K) {j k : ℕ} (hjk : k ≠ j) (x : K) :
    rd (wr Z j x) k = rd Z k := by
  unfold rd wr; split <;> simp_all

/-! ### Running steps in sequence -/

theorem stepN_halted (N : Noise K ι) (s : State K ι H) (h : step N s = none) (k : ℕ) :
    stepN N k s = ([], s) := by
  cases k <;> simp [stepN, h]

theorem stepN_add (N : Noise K ι) (a b : ℕ) (s : State K ι H) :
    stepN N (a + b) s =
      ((stepN N a s).1 ++ (stepN N b (stepN N a s).2).1, (stepN N b (stepN N a s).2).2) := by
  induction a generalizing s with
  | zero => simp [stepN]
  | succ a ih =>
    rw [Nat.add_right_comm]
    cases h : step N s with
    | none => simp [stepN, h, stepN_halted N s h]
    | some res => obtain ⟨e, s'⟩ := res; simp [stepN, h, ih]

theorem stepN_one (N : Noise K ι) {s s' : State K ι H} {e : Option K}
    (h : step N s = some (e, s')) : stepN N 1 s = (e.toList, s') := by
  simp [stepN, h]

/-! ### Main simulation lemma -/

/-- Running `Generate(n, t, p)` from a state where `Z(p) = y` takes `cost n` steps,
emits what `gen n t T(p) y` emits, leaves `y - (returned value)` in `Z(p)`, and does
not touch the slots of the frames below (depths `< d`, except `p`'s own slot). -/
theorem stepN_call (N : Noise K ι) (n : Tree K ι) :
    ∀ (d pd : ℕ) (t pT : K) (Z : Fin H → K) (stk : List (Frame K ι)),
      d + n.height ≤ H → pd < d →
      ∃ Z' : Fin H → K,
        stepN N (cost n) ⟨Z, .call n d t pT pd, stk⟩ =
          ((gen N n t pT (rd Z pd)).1, ⟨Z', .ret, stk⟩) ∧
        rd Z' pd = rd Z pd - (gen N n t pT (rd Z pd)).2 ∧
        ∀ j < d, j ≠ pd → rd Z' j = rd Z j := by
  induction n with
  | nil =>
    intro d pd t pT Z stk _ _
    exact ⟨Z, by simp [cost, stepN, step, gen], by simp [gen], fun _ _ _ => rfl⟩
  | node l T i r ihl ihr =>
    intro d pd t pT Z stk hH hp
    have hd : d < H := by simp only [Tree.height] at hH; omega
    have hdp : d ≠ pd := by omega
    -- The first step: draw Z(n), deduct it from Z(p), call the left sub-tree.
    set y := rd Z pd
    set z := y * (T - t) / (pT - t) + N.bridge t T pT i
    set Z1 := wr Z d z
    set Z2 := wr Z1 pd (rd Z1 pd - rd Z1 d)
    set f : Frame K ι := ⟨T, r, d, pT, pd⟩
    have h1 : step N ⟨Z, .call (.node l T i r) d t pT pd, stk⟩ =
        some (none, ⟨Z2, .call l (d + 1) t T d, f :: stk⟩) := rfl
    -- Slot `p` and slot `n` are different (`pd < d`): no aliasing.
    have hZ2d : rd Z2 d = z := by simp only [Z2, Z1]; rw [rd_wr_ne _ hdp, rd_wr_self _ hd]
    have hZ2p : rd Z2 pd = y - z := by
      simp only [Z2, Z1]; rw [rd_wr_self _ (by omega), rd_wr_ne _ hdp.symm, rd_wr_self _ hd]
    have hZ2 : ∀ j < d, j ≠ pd → rd Z2 j = rd Z j := by
      intro j hj hjp; simp only [Z2, Z1]; rw [rd_wr_ne _ hjp, rd_wr_ne _ (by omega)]
    -- The left sub-tree, with `n` as its right bracket.
    obtain ⟨Z3, hrun3, hZ3d, hZ3⟩ :=
      ihl (d + 1) d t T Z2 (f :: stk) (by simp only [Tree.height] at hH; omega) (by omega)
    rw [hZ2d] at hrun3 hZ3d
    -- Return to this frame: emit Z(n), tail-call the right sub-tree.
    have h2 : step N ⟨Z3, .ret, f :: stk⟩ =
        some (some (rd Z3 d), ⟨Z3, .call r (d + 1) T pT pd, stk⟩) := rfl
    have hZ3p : rd Z3 pd = y - z := by rw [hZ3 pd (by omega) (by omega), hZ2p]
    obtain ⟨Z4, hrun4, hZ4p, hZ4⟩ :=
      ihr (d + 1) pd T pT Z3 stk (by simp only [Tree.height] at hH; omega) (by omega)
    rw [hZ3p] at hrun4 hZ4p
    refine ⟨Z4, ?_, ?_, ?_⟩
    · simp only [cost, stepN_add, stepN_one N h1, hrun3, stepN_one N h2, hrun4, gen, hZ3d]
      simp [z, y]
    · rw [hZ4p]; simp only [gen, y, z]; ring
    · intro j hj hjp
      rw [hZ4 j (by omega) hjp, hZ3 j (by omega) (by omega), hZ2 j hj hjp]

/-! ### The whole plan -/

/-- **First formulation.** With an array of `plan.height` slots, the machine emits
exactly `plan.increments` (the alternate formulation), given enough steps; it then stops. -/
theorem machine_eq_increments (N : Noise K ι) (plan : Plan K ι) (fuel : ℕ)
    (hfuel : cost plan.left + 2 ≤ fuel) :
    (stepN N fuel (init N plan)).1 = plan.increments N := by
  have hH : 0 < plan.height := by simp [Plan.height]
  set Z0 : Fin plan.height → K := wr (fun _ => 0) 0 (N.root plan.T plan.i)
  set f0 : Frame K ι := ⟨plan.T, .nil, 0, plan.T, 0⟩
  have hinit : init N plan = ⟨Z0, .call plan.left 1 0 plan.T 0, [f0]⟩ := rfl
  obtain ⟨Z', hrun, hZ', -⟩ :=
    stepN_call N plan.left 1 0 0 plan.T Z0 [f0] (by simp [Plan.height]; omega) (by omega)
  have h0 : rd Z0 0 = N.root plan.T plan.i := rd_wr_self _ hH _
  rw [h0] at hrun hZ'
  -- Pop the root frame (emit Z(nT)), call its empty right sub-tree, and stop.
  have h1 : step N ⟨Z', .ret, [f0]⟩ =
      some (some (rd Z' 0), ⟨Z', .call .nil 1 plan.T plan.T 0, []⟩) := rfl
  have h2 : step N ⟨Z', .call .nil 1 plan.T plan.T 0, []⟩ = some (none, ⟨Z', .ret, []⟩) := rfl
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hfuel
  rw [show cost plan.left + 2 + k = cost plan.left + (1 + (1 + k)) by omega, hinit]
  simp only [stepN_add, hrun, stepN_one N h1, stepN_one N h2,
    stepN_halted N ⟨Z', .ret, []⟩ rfl, hZ', Plan.increments]
  simp

/-- Combined with Layer 1: the machine emits the reference Brownian-bridge increments. -/
theorem machine_eq_ref (N : Noise K ι) (plan : Plan K ι) (fuel : ℕ)
    (hfuel : cost plan.left + 2 ≤ fuel) :
    (stepN N fuel (init N plan)).1 = diffs 0 ((plan.refPath N).map Prod.snd) := by
  rw [machine_eq_increments N plan fuel hfuel, Plan.increments_eq]

end BrownianBridge
