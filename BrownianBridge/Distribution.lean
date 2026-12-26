/-
Layer 4: the distribution of the increments.

Take the draws from the noise used in practice (`stdNoise`): the root draws
`√T · ξᵢ`, and a node draws `√((T-t)(u-T)/(u-t)) · ξᵢ`. Suppose the times are
increasing, starting after 0, every node has its own QMC dimension, and the `ξᵢ`
are independent N(0, 1). Then the emitted increments are independent, and the
increment over `[s, s']` is N(0, s' - s). That is exactly the law of the increments
of a Wiener process at the plan's times.

The proof has two halves.

* **Algebra.** Each increment is a fixed linear combination `c ⬝ᵥ ξ` of the draws.
  Running `gen` with values in the space `Vec ι` of coefficient vectors, and the
  noise `vecNoise` (the draw `ξᵢ` is the unit vector `Vec.unit i`), computes these
  coefficient vectors `c` (`Plan.increments_stdNoise`). `genVecs_spec` shows that
  they are orthogonal, and that the squared length of each one is the length of its
  time step.
* **Probability.** Mathlib knows that linear combinations of independent Gaussians
  are jointly Gaussian, and that jointly Gaussian variables that are uncorrelated
  are independent. The covariance of `c ⬝ᵥ ξ` and `c' ⬝ᵥ ξ` is `c ⬝ᵥ c'`, so the
  algebra gives the independence and the variances.
-/
import BrownianBridge.Pathwise

namespace BrownianBridge

open Matrix

variable {ι : Type*}

/-- A vector with one real entry per QMC dimension.

Lean represents a vector as the function from an index to its entry, so this is
just another name for `ι → ℝ`. It is an `abbrev`, which Lean unfolds freely, so
everything Mathlib knows about `ι → ℝ` (addition, scaling, dot products) applies
to it unchanged.

In Layer 4, `Vec ι` is used for two purposes:

ⓐ Holding the values of the draws `ξᵢ`, i.e. as points in ℝ^ι.

ⓑ Holding the coefficients of a linear combination of the draws `ξᵢ`,
  i.e. as elements of the dual space to ⓐ.

The dot product `⬝ᵥ`, on a pair of elements from `Vec ι`, is translated differently
depending on the arguments:

- ⓑ ⬝ᵥ ⓐ: Evaluate ⓑ as a linear form (element of the dual space) against ⓐ.
- ⓑ ⬝ᵥ ⓑ: Take the inner product on ⓑ, defined to be the standard inner product
  on `ι → ℝ`.
  - This inner product is then shown, in `theorem covariance_dotProduct`, to be
    the covariance of the random variables that the arguments from ⓑ stand for.
  - The proof of `theorem genVecs_spec` uses test vectors `w` ∈ ⓑ to express
    that its outputs lie in a subspace (that is the span of the incoming
    increment and the sub-tree's draws).
-/
abbrev Vec (ι : Type*) := ι → ℝ

/-! ### The noise used in practice, and the QMC dimensions of a plan -/

/-- The draws used in practice, given the value `x i` of each N(0, 1) variable `ξᵢ`.

Think of `x` as giving a sample value corresponding to each dimension index `i`.
`stdNoise` then ‘implements’ the abstract concept of `Noise` using these real samples.
-/
noncomputable def stdNoise (x : Vec ι) : Noise ℝ ℝ ι where
  root T i := √T * x i
  bridge t T u i := √((T - t) * (u - T) / (u - t)) * x i

/-- QMC dimensions of the sub-tree, in in-order. -/
def Tree.dims {K : Type*} : Tree K ι → List ι
  | .nil => []
  | .node l _ i r => l.dims ++ i :: r.dims

def Plan.dims {K : Type*} (plan : Plan K ι) : List ι := plan.left.dims ++ [plan.i]

/-! ### Algebra: the coefficient vectors -/

variable [DecidableEq ι]

/-- The `i`-th unit vector: 1 in entry `i`, 0 elsewhere. As coefficients, it stands
for the draw `ξᵢ` alone. (Mathlib's name for it is `Pi.single i 1`.) -/
def Vec.unit (i : ι) : Vec ι := Pi.single i 1

/-! The facts about unit vectors that the proofs use. `@[simp]` lets the `simp`
tactic apply them automatically. -/

@[simp] theorem Vec.unit_self (i : ι) : Vec.unit i i = 1 := by simp [Vec.unit]

@[simp] theorem Vec.unit_ne {i j : ι} (h : j ≠ i) : Vec.unit i j = 0 := by
  simp [Vec.unit, h]

variable [Fintype ι]

/-- Dotting with the `i`-th unit vector (`Vec.unit`) picks out entry `i`. In Lean
that entry is just `x i`, since a vector is the function from an index to its entry.

`Vec.unit i` itself is always in ⓑ. `Vec ι` plays two roles, as explained in the
comments to that type, and Lean cannot tell them apart (they are the same type).
So this lemma is used in both, and what it means depends on the other argument `x`:

- `x` in ⓐ (a sample point). Here `⬝ᵥ` is the pairing of ⓑ with ⓐ: the projection
  `πᵢ` evaluated at the sample point `x`, which is just the coordinate `x i`
  of the sample point. No inner product is involved.

- `x` in ⓑ (a coefficient vector, written as `c` elsewhere).
  Here `⬝ᵥ` is the inner product on ⓑ.
  * `x i` extracts the coefficient for `ξᵢ` from `x`.
  * This lemma says that the inner product `Vec.unit i ⬝ᵥ x` equals that coefficient;
    it depends on `Vec.unit i` being orthonormal (across `i ∈ ι`).
  * By `theorem covariance_dotProduct`, the inner product is the covariance of
    `x ⬝ᵥ ξ` with `ξᵢ`. So `x i = 0` reads as
    “(the random variable represented by) `x` does not involve `ξᵢ`”,
    or equally, using orthonormality, “`x` is uncorrelated with `ξᵢ`”.
-/
@[simp] theorem Vec.unit_dotProduct (i : ι) (x : Vec ι) : Vec.unit i ⬝ᵥ x = x i := by
  simp [Vec.unit]

/-- The same as `Vec.unit_dotProduct`, with the unit vector on the right.

Both lemmas are needed because `simp` matches expressions by their exact form.
But in this file this lemma is used only with `x` in ⓑ, i.e. as the inner product on ⓑ.
-/
@[simp] theorem Vec.dotProduct_unit (i : ι) (x : Vec ι) : x ⬝ᵥ Vec.unit i = x i := by
  simp [Vec.unit]

/-- The draws as coefficient vectors: the draw `ξᵢ` alone is `Vec.unit i`, so the
root's draw `√T · ξᵢ` is `√T • Vec.unit i`, and similarly for the bridge draws. Run
with this noise, `gen` computes the coefficient vectors of the increments instead
of their values.

Compared to `stdNoise`, `vecNoise` abstracts out the sample values and the
random variables, but keeps the coefficients (with the square roots).  For
computing the covariances of what `gen` outputs, precise data on the
probability law is not needed, but only the assumption that the original
random variables have the identity as their covariance matrix: they are
uncorrelated, with variance 1.  (That they also have mean zero is needed only
for the means of the outputs.)  To get from "uncorrelated" to "independent",
and to get normal laws, `Plan.increments_law` also uses that the `ξᵢ` are jointly
Gaussian; that is the only place where the actual `N(0,1)` law enters.
-/
noncomputable def vecNoise : Noise ℝ (Vec ι) ι where
  root T i := √T • Vec.unit i
  bridge t T u i := √((T - t) * (u - T) / (u - t)) • Vec.unit i

/-- The coefficient vectors of a plan's increments. -/
noncomputable def Plan.coeffs (plan : Plan ℝ ι) : List (Vec ι) := plan.increments vecNoise

/-- Dot product with the draws `x`, as a linear map: it turns a coefficient vector
into the number it stands for. -/
def Vec.dotWith (x : Vec ι) : Vec ι →ₗ[ℝ] ℝ where
  toFun c := c ⬝ᵥ x
  map_add' a b := add_dotProduct a b x
  map_smul' r c := by simp [smul_dotProduct]

/-- The noise used in practice is the coefficient-vector noise, dotted with the
draws. -/
theorem stdNoise_eq_map (x : Vec ι) : stdNoise x = vecNoise.map (Vec.dotWith x) := by
  simp [stdNoise, vecNoise, Noise.map, Vec.dotWith]

/-- With the draws `x`, the plan's increments are the dot products of its coefficient
vectors with `x`. This follows from `Plan.increments_map` in Pathwise.lean: `gen`
commutes with linear maps. -/
theorem Plan.increments_stdNoise (x : Vec ι) (plan : Plan ℝ ι) :
    plan.increments (stdNoise x) = plan.coeffs.map (· ⬝ᵥ x) := by
  rw [stdNoise_eq_map, Plan.increments_map]
  rfl

/-- The coefficient vectors of the increments emitted for the sub-tree `n`, followed
by that of the remainder `W(u) - W(n.lastTime t)`, given the incoming increment's
coefficient vector `y`. -/
noncomputable def genVecs (n : Tree ℝ ι) (t u : ℝ) (y : Vec ι) : List (Vec ι) :=
  (gen vecNoise n t u y).1 ++ [y - (gen vecNoise n t u y).2]

/-- Main algebraic invariant, about the vectors `genVecs n t u y`.

Suppose the times are increasing from `t` to `u`, the sub-tree's dimensions are
distinct, and the incoming increment `y` has the variance `u - t` and does not use
the sub-tree's dimensions.

This theorem and its proof are purely algebraic, so they involve no calculations
involving the definition of (co)variance from probability theory.  The words
“(co)variance” are used here for exposition: what they refer to are the inner
products over `Vec ι`, with role ⓑ; they will be correctly interpreted as
(co)variances once `theorem covariance_dotProduct` makes the connection
with probability theory.

Let `v ∈ Vec ι` denote each of the outputs from `genVecs …`: the emitted
increments, followed by the remainder increment. Then:

1. The variances `v ⬝ᵥ v` are the lengths of the corresponding time steps.
2. The vectors `v` are orthogonal, so the increments are uncorrelated.
3. If `w ∈ Vec ι` represents a random variable uncorrelated with the
   incoming increment (`w ⬝ᵥ y = 0`), and does not involve any of the sub-tree's
   draws (`w i = 0` for `i ∈ n.dims`), then that random variable is
   uncorrelated with every output (`w ⬝ᵥ v = 0`).
   -/
theorem genVecs_spec (n : Tree ℝ ι) (t u : ℝ) (y : Vec ι)
    (hs : (t :: (n.times ++ [u])).Pairwise (· < ·)) (hd : n.dims.Nodup)
    (hy : y ⬝ᵥ y = u - t) (hyd : ∀ i ∈ n.dims, y i = 0) :
    (genVecs n t u y).map (fun v ↦ v ⬝ᵥ v) = diffs t (n.times ++ [u]) ∧
      (genVecs n t u y).Pairwise (fun v v' ↦ v ⬝ᵥ v' = 0) ∧
      ∀ w : Vec ι, w ⬝ᵥ y = 0 → (∀ i ∈ n.dims, w i = 0) →
        ∀ v ∈ genVecs n t u y, w ⬝ᵥ v = 0 := by
  induction n generalizing t u y with
  | nil =>
    simp_all [genVecs, gen, Tree.times, diffs]
  | node l T i r ihl ihr =>
    -- Facts about the times and dimensions.
    have hsl : (t :: (l.times ++ [T])).Pairwise (· < ·) :=
      hs.sublist (by simp [Tree.times])
    have hsr : (T :: (r.times ++ [u])).Pairwise (· < ·) :=
      hs.sublist (by simp [Tree.times])
    have htT : t < T := List.rel_of_pairwise_cons hs (by simp [Tree.times])
    have hTu : T < u := List.rel_of_pairwise_cons hsr (by simp)
    simp only [Tree.dims, List.nodup_append, List.nodup_cons] at hd
    obtain ⟨hdl, ⟨hil, hdr⟩, hlr⟩ := hd
    have hil' : ∀ j ∈ l.dims, j ≠ i := fun j hj ↦ hlr j hj i List.mem_cons_self
    have hir' : ∀ j ∈ r.dims, j ≠ i := fun j hj h ↦ hil (h ▸ hj)
    have hyl : ∀ j ∈ l.dims, y j = 0 := fun j hj ↦ hyd j (by simp [Tree.dims, hj])
    have hyr : ∀ j ∈ r.dims, y j = 0 := fun j hj ↦ hyd j (by simp [Tree.dims, hj])
    have hyi : y i = 0 := hyd i (by simp [Tree.dims])
    -- The node's draw `z`, the increment over `[t, T]`, has coefficient vector
    -- `a • y + σ • e`.
    simp only [genVecs, gen] at *
    rw [show (vecNoise : Noise ℝ (Vec ι) ι).bridge t T u i =
      √((T - t) * (u - T) / (u - t)) • Vec.unit i from rfl]
    generalize ha : (T - t) / (u - t) = a
    generalize hσ : √((T - t) * (u - T) / (u - t)) = σ
    generalize he : Vec.unit i = e
    generalize hz : a • y + σ • e = z
    have hut : u - t ≠ 0 := by linarith
    have hσσ : σ * σ * (u - t) = (T - t) * (u - T) := by
      rw [← hσ, Real.mul_self_sqrt (div_nonneg (by nlinarith) (by linarith))]
      field_simp
    have hau : a * (u - t) = T - t := by rw [← ha]; field_simp
    -- `y` does not involve the node's own draw `ξᵢ`: `y ⬝ᵥ e = y i = 0`.
    have hye : y ⬝ᵥ e = 0 := by rw [← he, Vec.dotProduct_unit]; exact hyi
    -- `ξᵢ` has variance 1: `e ⬝ᵥ e = e i = 1`.
    have hee : e ⬝ᵥ e = 1 := by rw [← he, Vec.dotProduct_unit, Vec.unit_self]
    have hzy : z ⬝ᵥ y = T - t := by
      simp [← hz, add_dotProduct, dotProduct_comm e y, hye, hy, hau]
    have hzz : z ⬝ᵥ z = T - t := by
      have : z ⬝ᵥ z = a * a * (u - t) + σ * σ := by
        simp [← hz, add_dotProduct, dotProduct_add, dotProduct_comm e y, hye, hy, hee]; ring
      rw [this]
      rw [← ha] at *
      field_simp
      linear_combination hσσ
    have hzyz : z ⬝ᵥ (y - z) = 0 := by simp [dotProduct_sub, hzy, hzz]
    have hyzyz : (y - z) ⬝ᵥ (y - z) = u - T := by
      simp only [dotProduct_sub, sub_dotProduct, hy, hzy, hzz, dotProduct_comm y z]; ring
    have hzd : ∀ j, j ≠ i → y j = 0 → z j = 0 := by
      intro j hji hyj; simp [← hz, ← he, hyj, hji]
    have hzl : ∀ j ∈ l.dims, z j = 0 := fun j hj ↦ hzd j (hil' j hj) (hyl j hj)
    have hyzr : ∀ j ∈ r.dims, (y - z) j = 0 := fun j hj ↦ by
      simp [hyr j hj, hzd j (hir' j hj) (hyr j hj)]
    -- The induction hypotheses for the two sub-trees.
    obtain ⟨hl1, hl2, hl3⟩ := ihl t T z hsl hdl hzz hzl
    obtain ⟨hr1, hr2, hr3⟩ := ihr T u (y - z) hsr hdr hyzyz hyzr
    generalize gen vecNoise l t T z = L at *
    generalize gen vecNoise r T u (y - z) = R at *
    -- The node's vectors are the left sub-tree's followed by the right sub-tree's.
    rw [show (L.1 ++ (z - L.2) :: R.1) ++ [y - (z + R.2)] =
        (L.1 ++ [z - L.2]) ++ (R.1 ++ [y - z - R.2]) by simp [sub_add_eq_sub_sub]]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.map_append, hl1, hr1]
      simp [Tree.times, diffs_append, diffs]
    · refine List.pairwise_append.2 ⟨hl2, hr2, fun v hv v' hv' ↦ ?_⟩
      -- A right vector is orthogonal to `z` and does not use the left dimensions,
      -- so it is orthogonal to every left vector.
      have h1 : z ⬝ᵥ v' = 0 := hr3 z hzyz (fun j hj ↦ hzd j (hir' j hj) (hyr j hj)) v' hv'
      -- Test with `w = Vec.unit j`, the left sub-tree's draw `ξⱼ`. Dotting with it
      -- picks out entry `j`, so the test's hypotheses say `(y - z) j = 0` and that
      -- `ξⱼ` is not a right draw, and its conclusion says `v' j = 0`.
      have h2 : ∀ j ∈ l.dims, v' j = 0 := fun j hj ↦ by
        have := hr3 (Vec.unit j)
          (by simp [hyl j hj, hzl j hj])
          (fun k hk ↦ by
            simp [Ne.symm (hlr j hj k (by simp [hk]))])
          v' hv'
        simpa using this
      rw [dotProduct_comm]
      exact hl3 v' (by rw [dotProduct_comm]; exact h1) h2 v hv
    · intro w hw hwd v hv
      -- `w ⬝ᵥ z = a (w ⬝ᵥ y) + σ (w ⬝ᵥ e) = a · 0 + σ · (w i) = 0`, since `w` does not
      -- involve the node's draw `ξᵢ`.
      have hwz : w ⬝ᵥ z = 0 := by
        rw [← hz, dotProduct_add, dotProduct_smul, dotProduct_smul, hw, ← he,
          Vec.dotProduct_unit, hwd i (by simp [Tree.dims])]
        simp
      rcases List.mem_append.1 hv with hv | hv
      · exact hl3 w hwz (fun j hj ↦ hwd j (by simp [Tree.dims, hj])) v hv
      · exact hr3 w (by rw [dotProduct_sub, hw, hwz, sub_zero])
          (fun j hj ↦ hwd j (by simp [Tree.dims, hj])) v hv

theorem diffs_length (a : ℝ) (xs : List ℝ) : (diffs a xs).length = xs.length := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => simp [diffs, ih]

/-- The algebraic result for a whole plan: the coefficient vectors are orthogonal,
and the squared length of each one is its time step. -/
theorem Plan.coeffs_spec (plan : Plan ℝ ι)
    (hs : (0 :: plan.times).Pairwise (· < ·)) (hd : plan.dims.Nodup) :
    plan.coeffs.map (fun v ↦ v ⬝ᵥ v) = diffs 0 plan.times ∧
      plan.coeffs.Pairwise (fun v v' ↦ v ⬝ᵥ v' = 0) := by
  have hT : 0 < plan.T := List.rel_of_pairwise_cons hs (by simp [Plan.times])
  simp only [Plan.dims, List.nodup_append, List.nodup_cons] at hd
  obtain ⟨hdl, -, hi⟩ := hd
  obtain ⟨h1, h2, -⟩ := genVecs_spec plan.left 0 plan.T (√plan.T • Vec.unit plan.i) hs hdl
    (by simp [Real.mul_self_sqrt hT.le])
    (fun j hj ↦ by simp [hi j hj plan.i List.mem_cons_self])
  exact ⟨h1, h2⟩

theorem Plan.coeffs_length (plan : Plan ℝ ι)
    (hs : (0 :: plan.times).Pairwise (· < ·)) (hd : plan.dims.Nodup) :
    plan.coeffs.length = plan.times.length := by
  simpa [diffs_length] using congrArg List.length (plan.coeffs_spec hs hd).1

/-! ### Probability -/

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : ι → Ω → ℝ}

/-- For independent N(0, 1) draws, the covariance of `c ⬝ᵥ ξ` and `c' ⬝ᵥ ξ` is `c ⬝ᵥ c'`. -/
theorem covariance_dotProduct (hlaw : ∀ i, HasLaw (ξ i) (gaussianReal 0 1) P)
    (hind : iIndepFun ξ P) (c c' : Vec ι) :
    cov[fun ω ↦ c ⬝ᵥ (ξ · ω), fun ω ↦ c' ⬝ᵥ (ξ · ω); P] = c ⬝ᵥ c' := by
  have := hind.isProbabilityMeasure
  have hm : ∀ i, MemLp (ξ i) 2 P := fun i ↦ (hlaw i).hasGaussianLaw.memLp_two
  have hcov : ∀ i j, cov[ξ i, ξ j; P] = if i = j then 1 else 0 := by
    intro i j
    split_ifs with h
    · subst h
      rw [covariance_self (hlaw i).aemeasurable, (hlaw i).variance_eq, variance_id_gaussianReal]
      simp
    · exact (hind.indepFun h).covariance_eq_zero (hm i) (hm j)
  simp only [dotProduct]
  rw [covariance_fun_sum_fun_sum (fun i ↦ (hm i).const_mul _) (fun i ↦ (hm i).const_mul _)]
  simp only [covariance_const_mul_left, covariance_const_mul_right, hcov]
  simp [mul_comm (c' _)]

omit [DecidableEq ι] in
/-- For independent N(0, 1) draws, `c ⬝ᵥ ξ` has mean 0. -/
theorem integral_dotProduct (hlaw : ∀ i, HasLaw (ξ i) (gaussianReal 0 1) P) (c : Vec ι) :
    P[fun ω ↦ c ⬝ᵥ (ξ · ω)] = 0 := by
  simp only [dotProduct]
  rw [integral_finsetSum _ (fun i _ ↦ (hlaw i).hasGaussianLaw.integrable.const_mul _)]
  have h0 : ∀ i, P[ξ i] = 0 := fun i ↦ by rw [(hlaw i).integral_eq, integral_id_gaussianReal]
  simp [integral_const_mul, h0]

omit [DecidableEq ι] in
/-- Any finite family of linear combinations of independent N(0, 1) draws is jointly
Gaussian. -/
theorem hasGaussianLaw_dotProduct (hlaw : ∀ i, HasLaw (ξ i) (gaussianReal 0 1) P)
    (hind : iIndepFun ξ P) {κ : Type*} [Fintype κ] (c : κ → Vec ι) :
    HasGaussianLaw (fun ω k ↦ c k ⬝ᵥ (ξ · ω)) P := by
  have hG : HasGaussianLaw (fun ω ↦ (ξ · ω)) P :=
    iIndepFun.hasGaussianLaw (fun i ↦ (hlaw i).hasGaussianLaw) hind
  let L : Vec ι →L[ℝ] (κ → ℝ) := LinearMap.toContinuousLinearMap (Matrix.mulVecLin (Matrix.of c))
  convert hG.map L using 1
  funext ω k
  simp [L, Matrix.mulVec]

/-- **Layer 4.** Suppose the plan's times are increasing and start after 0, its nodes
use distinct QMC dimensions, and the draws `ξᵢ` are independent N(0, 1). Then the
emitted increments are independent, and the `k`-th one is N(0, Δtₖ), where
`Δtₖ` is the `k`-th step of the plan's times starting from 0. -/
theorem Plan.increments_law (plan : Plan ℝ ι)
    (hs : (0 :: plan.times).Pairwise (· < ·)) (hd : plan.dims.Nodup)
    (hlaw : ∀ i, HasLaw (ξ i) (gaussianReal 0 1) P) (hind : iIndepFun ξ P) :
    iIndepFun (fun (k : Fin plan.times.length) ω ↦
        (plan.increments (stdNoise (ξ · ω))).getD k 0) P ∧
      ∀ k : Fin plan.times.length,
        HasLaw (fun ω ↦ (plan.increments (stdNoise (ξ · ω))).getD k 0)
          (gaussianReal 0 ((diffs 0 plan.times).getD k 0).toNNReal) P := by
  obtain ⟨h1, h2⟩ := plan.coeffs_spec hs hd
  have hlen := plan.coeffs_length hs hd
  -- The coefficient vector of the `k`-th increment.
  let c : Fin plan.times.length → Vec ι := fun k ↦ plan.coeffs[k]
  have hX : ∀ (k : Fin plan.times.length) ω,
      (plan.increments (stdNoise (ξ · ω))).getD k 0 = c k ⬝ᵥ (ξ · ω) := by
    intro k ω
    rw [Plan.increments_stdNoise, List.getD_eq_getElem _ _ (by simp [hlen])]
    simp [c]
  have horth : ∀ j k : Fin plan.times.length, j ≠ k → c j ⬝ᵥ c k = 0 := by
    intro j k hjk
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjk) with h | h
    · exact List.pairwise_iff_getElem.1 h2 j k _ _ h
    · rw [dotProduct_comm]; exact List.pairwise_iff_getElem.1 h2 k j _ _ h
  have hvar : ∀ k : Fin plan.times.length, c k ⬝ᵥ c k = (diffs 0 plan.times).getD k 0 := by
    intro k
    rw [← h1, List.getD_eq_getElem _ _ (by simp [hlen])]
    simp [c]
  simp only [hX]
  have hG := hasGaussianLaw_dotProduct hlaw hind c
  refine ⟨hG.iIndepFun_of_covariance_eq_zero fun j k hjk ↦ ?_, fun k ↦ ⟨by fun_prop, ?_⟩⟩
  · rw [covariance_dotProduct hlaw hind, horth j k hjk]
  · rw [(hG.eval k).map_eq_gaussianReal, integral_dotProduct hlaw,
      ← covariance_self (by fun_prop), covariance_dotProduct hlaw hind, hvar]

end BrownianBridge
