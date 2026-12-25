/-
The machine in Machine.lean emits the same increments as `gen` (and hence, by
Pathwise.lean, as the reference Brownian bridge), using only `Plan.slots` slots.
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

/-- Run `Generate(n, t, p)`, where the parent `p` is the top frame (in slot
`rest.length`) and `Z(p) = y`. It takes `cost n` steps, emits what `gen n t T(p) y`
emits, leaves `y - (returned value)` in `Z(p)`, and does not touch the slots of the
frames below `p`. -/
theorem stepN_call (N : Noise K ι) (n : Tree K ι) :
    ∀ (t : K) (Z : Fin H → K) (p : Frame K ι) (rest : List (Frame K ι)),
      rest.length + 1 + n.slots ≤ H →
      ∃ Z' : Fin H → K,
        stepN N (cost n) ⟨Z, .call n t, p :: rest⟩ =
          ((gen N n t p.T (rd Z rest.length)).1, ⟨Z', .ret, p :: rest⟩) ∧
        rd Z' rest.length = rd Z rest.length - (gen N n t p.T (rd Z rest.length)).2 ∧
        ∀ j < rest.length, rd Z' j = rd Z j := by
  induction n with
  | nil =>
    intro t Z p rest _
    exact ⟨Z, by simp [cost, stepN, step, gen], by simp [gen], fun _ _ => rfl⟩
  | node l T i r ihl ihr =>
    intro t Z p rest hH
    simp only [Tree.slots] at hH
    -- n's slot is one above p's.
    have hd : rest.length + 1 < H := by omega
    -- The first step: draw Z(n), deduct it from Z(p), call the left sub-tree.
    set y := rd Z rest.length
    set z := y * (T - t) / (p.T - t) + N.bridge t T p.T i
    set Z1 := wr Z (rest.length + 1) z
    set Z2 := wr Z1 rest.length (rd Z1 rest.length - rd Z1 (rest.length + 1))
    set n' : Frame K ι := ⟨T, r⟩
    have h1 : step N ⟨Z, .call (.node l T i r) t, p :: rest⟩ =
        some (none, ⟨Z2, .call l t, n' :: p :: rest⟩) := rfl
    have hZ2d : rd Z2 (rest.length + 1) = z := by
      simp only [Z2, Z1]; rw [rd_wr_ne _ (by omega), rd_wr_self _ hd]
    have hZ2p : rd Z2 rest.length = y - z := by
      simp only [Z2, Z1]; rw [rd_wr_self _ (by omega), rd_wr_ne _ (by omega), rd_wr_self _ hd]
    have hZ2 : ∀ j < rest.length, rd Z2 j = rd Z j := by
      intro j hj; simp only [Z2, Z1]; rw [rd_wr_ne _ (by omega), rd_wr_ne _ (by omega)]
    -- The left sub-tree, with n's frame on top.
    obtain ⟨Z3, hrun3, hZ3d, hZ3⟩ := ihl t Z2 n' (p :: rest) (by simp; omega)
    simp only [List.length_cons] at hrun3 hZ3d hZ3
    rw [hZ2d] at hrun3 hZ3d
    -- Return to n's frame: emit Z(n), pop it, tail-call the right sub-tree.
    have h2 : step N ⟨Z3, .ret, n' :: p :: rest⟩ =
        some (some (rd Z3 (rest.length + 1)), ⟨Z3, .call r T, p :: rest⟩) := rfl
    have hZ3p : rd Z3 rest.length = y - z := by rw [hZ3 _ (by omega), hZ2p]
    obtain ⟨Z4, hrun4, hZ4p, hZ4⟩ := ihr T Z3 p rest (by omega)
    rw [hZ3p] at hrun4 hZ4p
    refine ⟨Z4, ?_, ?_, ?_⟩
    · simp only [cost, stepN_add, stepN_one N h1, hrun3, stepN_one N h2, hrun4, gen, hZ3d]
      simp [z, y, n']
    · rw [hZ4p]; simp only [gen, y, z]; ring
    · intro j hj
      rw [hZ4 j hj, hZ3 j (by omega), hZ2 j hj]

/-! ### The whole plan -/

/-- **First formulation.** With an array of `plan.slots` values, the machine emits
exactly `plan.increments` (the alternate formulation), given enough steps; it then stops. -/
theorem machine_eq_increments (N : Noise K ι) (plan : Plan K ι) (fuel : ℕ)
    (hfuel : cost plan.left + 2 ≤ fuel) :
    (stepN N fuel (init N plan)).1 = plan.increments N := by
  have hH : 0 < plan.slots := by simp [Plan.slots]
  set Z0 : Fin plan.slots → K := wr (fun _ => 0) 0 (N.root plan.T plan.i)
  set root : Frame K ι := ⟨plan.T, .nil⟩
  have hinit : init N plan = ⟨Z0, .call plan.left 0, [root]⟩ := rfl
  obtain ⟨Z', hrun, hZ', -⟩ :=
    stepN_call N plan.left 0 Z0 root [] (by simp [Plan.slots]; omega)
  have h0 : rd Z0 0 = N.root plan.T plan.i := rd_wr_self _ hH _
  simp only [List.length_nil] at hrun hZ'
  rw [h0] at hrun hZ'
  -- Pop the root frame (emit Z(nT)), call its empty right sub-tree, and stop.
  have h1 : step N ⟨Z', .ret, [root]⟩ =
      some (some (rd Z' 0), ⟨Z', .call .nil plan.T, []⟩) := rfl
  have h2 : step N ⟨Z', .call .nil plan.T, []⟩ = some (none, ⟨Z', .ret, []⟩) := rfl
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hfuel
  rw [show cost plan.left + 2 + k = cost plan.left + (1 + (1 + k)) by omega, hinit]
  simp only [stepN_add, hrun, stepN_one N h1, stepN_one N h2,
    stepN_halted N ⟨Z', .ret, []⟩ rfl, hZ', Plan.increments]
  simp [root]

/-- Combined with Layer 1: the machine emits the reference Brownian-bridge increments. -/
theorem machine_eq_ref (N : Noise K ι) (plan : Plan K ι) (fuel : ℕ)
    (hfuel : cost plan.left + 2 ≤ fuel) :
    (stepN N fuel (init N plan)).1 = diffs 0 ((plan.refPath N).map Prod.snd) := by
  rw [machine_eq_increments N plan fuel hfuel, Plan.increments_eq]

/-- The machine never needs more slots than the plan's tree height. -/
theorem Tree.slots_le_height {K ι : Type*} (n : Tree K ι) : n.slots ≤ n.height := by
  induction n with
  | nil => rfl
  | node l T i r ihl ihr => simp only [Tree.slots, Tree.height]; omega

theorem Plan.slots_le_height {K ι : Type*} (plan : Plan K ι) : plan.slots ≤ plan.height := by
  simp only [Plan.slots, Plan.height]; have := plan.left.slots_le_height; omega

end BrownianBridge
