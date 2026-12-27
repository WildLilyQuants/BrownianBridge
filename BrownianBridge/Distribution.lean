/-
Layer 4: the distribution of the increments.

Suppose the times for the Brownian-bridge plan are increasing, starting after 0,
every node has its own QMC dimension, and the `ξᵢ` are independent random
variables distributed as `N(0, 1)`.

Then the proofs in this file show that the emitted increments are independent,
and the increment over `[s, s']` is `N(0, s' - s)`. That is exactly the law of
the increments of a Wiener process at the plan's times.

The proofs here are deliberately coordinate-free.  In the author's opinion, they
are more elegant than the proofs with coordinate calculations, which reside in
earlier revisions:

  - That there are really two vector spaces involved (see below) is inherent
    to the structure of the proof.
  - But the proofs with coordinate calculations used the same type in Lean,
    `Vec ι` for both spaces, and the dot product `⬝ᵥ` for both the
    pairing and the covariance.  For a human to understand the proof well,
    extensive comments distinguishing the two roles of `Vec ι` and `⬝ᵥ` had
    to be written anyway.
  - In the current coordinate-free proof, the algebra states what actually
    makes the proof work: the draws are orthonormal for the covariance.
    It no longer has to say "the dot product happens to be the covariance".
  - The preceding point also makes the proof reusable as is for correlated
    draws: only `B` and the two `_proj` lemmas would change.
  - Fortunately, thanks to Mathlib being built on similar coordinate-free
    foundations, the coordinate-free proof experiences little friction,
    and in fact some steps from the old proof got simpler.

Two vector spaces are involved, and here they have different types:

ⓐ `Vec ι = ι → ℝ`, the sample points `x`: one value `x i` per QMC dimension. The
  draws together are one random sample point `ξ = (ξᵢ)ᵢ`.

ⓑ `StrongDual ℝ (Vec ι)`, the continuous linear functionals `L : Vec ι →L[ℝ] ℝ`.
  A functional `L` stands for the random variable `L ξ`. The draw `ξᵢ` alone is the
  coordinate projection `proj i`, so `(proj i) x = x i`.

The pairing of ⓑ with ⓐ is function application, `L x`. There is no inner product
on ⓐ at all. The covariance is a symmetric bilinear form on ⓑ,
`covarianceBilinDual μ`, where `μ` is the law of `ξ`, i.e. a probability measure on
ⓐ. Mathlib defines it directly from `μ` with no reference to coordinates.

The proof has two halves.

* **Algebra** (no coordinates). Take *any* real vector space `V`, a symmetric
  bilinear form `B` on it (read: covariance), and vectors `e i` that are orthonormal
  for `B` (read: independent draws with variance 1). Run `gen` with the draws
  `√… • e i` (`drawNoise e`). Then `genVecs_spec` shows that the outputs are
  orthogonal for `B`, and that `B v v` is the length of each time step. Neither `V`
  nor `B` needs a basis, and the `e i` need not span `V`.
* **Probability.** Take `V` = ⓑ, `e i = proj i`, and `B` the covariance form of the
  law of `ξ`. Coordinates enter only here, because the hypotheses are stated in
  coordinates: independent `N(0, 1)` draws make `B (proj i) (proj j)` equal to 1 if
  `i = j` and 0 otherwise. Mathlib then knows that `(L ξ)` for a family of `L` is
  jointly Gaussian, and that uncorrelated jointly Gaussian variables are independent.
-/
import BrownianBridge.Pathwise

namespace BrownianBridge

variable {ι : Type*}

/-- A sample point: one real value per QMC dimension, i.e. a point of ℝ^ι (role ⓐ).

Lean represents a vector as the function from an index to its entry, so this is
just another name for `ι → ℝ`. It is an `abbrev`, which Lean unfolds freely.

Unlike the previous "coordinateful" proof, coefficient vectors (role ⓑ)
do **not** use this type. They are elements of `StrongDual ℝ (Vec ι)`. So
a `Vec ι` is never dotted with anything: the only way to get a number out of it
is to apply a functional, `L x`.
-/
abbrev Vec (ι : Type*) := ι → ℝ

/-! ### The draws, and the QMC dimensions of a plan -/

/-- The draws as vectors: the draw `ξᵢ` alone is represented by the vector `e i`.

This is the only definition of the draws in Layer 4. It is used with two spaces `V`:

* `V = ℝ`, with `e = x` a sample point: the numbers used in practice (`stdNoise`);
* `V` = ⓑ, with `e = proj`: the projections over the vector-valued draws that
  extract the value for each coordinate (`Plan.coeffs`).

The multipliers with the square roots seen below are the well-known ones to scale
up a draw distributed as `N(0,1)` to have the desired variances.
-/
noncomputable def drawNoise {V : Type*} [AddCommGroup V] [Module ℝ V] (e : ι → V) :
    Noise ℝ V ι where
  root T i := √T • e i
  bridge t T u i := √((T - t) * (u - T) / (u - t)) • e i

/-- Applying a linear map to the draws is the same as applying it to the vectors
`e i`. -/
theorem drawNoise_map {V V' : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup V']
    [Module ℝ V'] (f : V →ₗ[ℝ] V') (e : ι → V) :
    (drawNoise e).map f = drawNoise (f ∘ e) := by
  simp [Noise.map, drawNoise]

/-- The draws used in practice, given the value `x i` of each `N(0, 1)` variable `ξᵢ`.

Think of `x` as giving a sample value corresponding to each dimension index `i`.
`stdNoise` then ‘implements’ the abstract concept of `Noise` using these real samples.

It is `drawNoise` with `V = ℝ`, where scaling `•` is multiplication: the root draws
`√T * x i`, and a node draws `√((T-t)(u-T)/(u-t)) * x i`. It is an `abbrev`, so
Lean unfolds it to `drawNoise x` freely; the separate name is for the reader.

In Layer 4, the vector `x` is always `ξ · ω`, for some element `ω ∈ Ω`
of the probability sample space.
-/
noncomputable abbrev stdNoise (x : Vec ι) : Noise ℝ ℝ ι := drawNoise x

/-- QMC dimensions of the sub-tree, in in-order. -/
def Tree.dims {K : Type*} : Tree K ι → List ι
  | .nil => []
  | .node l _ i r => l.dims ++ i :: r.dims

def Plan.dims {K : Type*} (plan : Plan K ι) : List ι := plan.left.dims ++ [plan.i]

/-! ### Algebra, in an abstract space with a bilinear form

Nothing in this section refers to coordinates, probability, or ℝ^ι. -/

section Algebra

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The vectors of the increments emitted for the sub-tree `n`, followed by that of
the remainder `W(u) - W(n.lastTime t)`, given the incoming increment's vector `y`. -/
noncomputable def genVecs (e : ι → V) (n : Tree ℝ ι) (t u : ℝ) (y : V) : List V :=
  (gen (drawNoise e) n t u y).1 ++ [y - (gen (drawNoise e) n t u y).2]

/-- Main algebraic invariant, about the vectors `genVecs e n t u y`.

In this theorem, `B` is any symmetric bilinear form on `V`, such that `e i` are
orthonormal for it. The words “(co)variance” and “uncorrelated” are used here
only for exposition: they mean the values of `B`. Only in the probability section
does `B` become the actual covariance.

Suppose the times are increasing from `t` to `u`, the sub-tree's dimensions are
distinct, and the incoming increment `y` has the variance `u - t` and is
uncorrelated with the sub-tree's draws. Let `v` denote each of the outputs
from `genVecs e n t u y`: emitted increments, followed by the remainder increment.

Then:

1. The variances `B v v` are the lengths of the corresponding time steps.
2. The vectors `v` are orthogonal, so the increments are uncorrelated.
3. Any `w` that is uncorrelated with the incoming increment (`B w y = 0`)
   and with the sub-tree's draws (`B w (e i) = 0` for `i ∈ n.dims`), is
   uncorrelated with every output (`B w v = 0`).

A "coordinateful" proof would have the hypotheses `y i = 0` and `w i = 0` read
off coordinates, and would also need `Vec.unit i ⬝ᵥ c = c i` to turn them into
statements about the dot product. Here the hypotheses are stated directly using
`B`; in particular, `B y (e i) = 0` and `B w (e i) = 0`.
-/
theorem genVecs_spec (B : LinearMap.BilinForm ℝ V) (hB : ∀ v w, B v w = B w v)
    (e : ι → V) (he1 : ∀ i, B (e i) (e i) = 1) (he0 : ∀ i j, i ≠ j → B (e i) (e j) = 0)
    (n : Tree ℝ ι) (t u : ℝ) (y : V)
    (hs : (t :: (n.times ++ [u])).Pairwise (· < ·)) (hd : n.dims.Nodup)
    (hy : B y y = u - t) (hyd : ∀ i ∈ n.dims, B y (e i) = 0) :
    (genVecs e n t u y).map (fun v ↦ B v v) = diffs t (n.times ++ [u]) ∧
      (genVecs e n t u y).Pairwise (fun v v' ↦ B v v' = 0) ∧
      ∀ w : V, B w y = 0 → (∀ i ∈ n.dims, B w (e i) = 0) →
        ∀ v ∈ genVecs e n t u y, B w v = 0 := by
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
    have hyl : ∀ j ∈ l.dims, B y (e j) = 0 := fun j hj ↦ hyd j (by simp [Tree.dims, hj])
    have hyr : ∀ j ∈ r.dims, B y (e j) = 0 := fun j hj ↦ hyd j (by simp [Tree.dims, hj])
    -- The node's draw `z`, the increment over `[t, T]`, is `a • y + σ • e i`.
    simp only [genVecs, gen] at *
    rw [show (drawNoise e).bridge t T u i = √((T - t) * (u - T) / (u - t)) • e i from rfl]
    generalize ha : (T - t) / (u - t) = a
    generalize hσ : √((T - t) * (u - T) / (u - t)) = σ
    generalize hz : a • y + σ • e i = z
    have hut : u - t ≠ 0 := by linarith
    have hσσ : σ * σ * (u - t) = (T - t) * (u - T) := by
      rw [← hσ, Real.mul_self_sqrt (div_nonneg (by nlinarith) (by linarith))]
      field_simp
    have hau : a * (u - t) = T - t := by rw [← ha]; field_simp
    -- `y` is uncorrelated with the node's own draw `ξᵢ`: a hypothesis, as stated.
    have hye : B y (e i) = 0 := hyd i (by simp [Tree.dims])
    have hzy : B z y = T - t := by
      simp [← hz, hy, hB (e i) y, hye, hau]
    have hzz : B z z = T - t := by
      have : B z z = a * a * (u - t) + σ * σ := by
        simp [← hz, hy, hB (e i) y, hye, he1]; ring
      rw [this]
      rw [← ha] at *
      field_simp
      linear_combination hσσ
    have hzyz : B z (y - z) = 0 := by simp [hzy, hzz]
    have hyzyz : B (y - z) (y - z) = u - T := by
      simp only [map_sub, LinearMap.sub_apply, hy, hzy, hzz, hB y z]; ring
    -- `z` is uncorrelated with any other draw `ξⱼ` that `y` is uncorrelated with.
    have hzd : ∀ j, j ≠ i → B y (e j) = 0 → B z (e j) = 0 := by
      intro j hji hyj; simp [← hz, hyj, he0 i j hji.symm]
    have hzl : ∀ j ∈ l.dims, B z (e j) = 0 := fun j hj ↦ hzd j (hil' j hj) (hyl j hj)
    have hyzr : ∀ j ∈ r.dims, B (y - z) (e j) = 0 := fun j hj ↦ by
      simp [hyr j hj, hzd j (hir' j hj) (hyr j hj)]
    -- The induction hypotheses for the two sub-trees.
    obtain ⟨hl1, hl2, hl3⟩ := ihl t T z hsl hdl hzz hzl
    obtain ⟨hr1, hr2, hr3⟩ := ihr T u (y - z) hsr hdr hyzyz hyzr
    generalize gen (drawNoise e) l t T z = L at *
    generalize gen (drawNoise e) r T u (y - z) = R at *
    -- The node's vectors are the left sub-tree's followed by the right sub-tree's.
    rw [show (L.1 ++ (z - L.2) :: R.1) ++ [y - (z + R.2)] =
        (L.1 ++ [z - L.2]) ++ (R.1 ++ [y - z - R.2]) by simp [sub_add_eq_sub_sub]]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.map_append, hl1, hr1]
      simp [Tree.times, diffs_append, diffs]
    · refine List.pairwise_append.2 ⟨hl2, hr2, fun v hv v' hv' ↦ ?_⟩
      -- A right vector is orthogonal to `z` and to the left draws, so it is
      -- orthogonal to every left vector.
      have h1 : B z v' = 0 := hr3 z hzyz (fun j hj ↦ hzd j (hir' j hj) (hyr j hj)) v' hv'
      -- Test with `w = e j`, a left sub-tree's draw. It is uncorrelated with `y - z`
      -- and with the right draws, so with `v'`.
      have h2 : ∀ j ∈ l.dims, B v' (e j) = 0 := fun j hj ↦ by
        rw [hB]
        exact hr3 (e j)
          (by simp [hB (e j) y, hB (e j) z, hyl j hj, hzl j hj])
          (fun k hk ↦ he0 j k (hlr j hj k (by simp [hk])))
          v' hv'
      rw [hB]
      exact hl3 v' (by rw [hB]; exact h1) h2 v hv
    · intro w hw hwd v hv
      -- `B w z = a (B w y) + σ (B w (e i)) = 0`.
      have hwz : B w z = 0 := by
        simp [← hz, hw, hwd i (by simp [Tree.dims])]
      rcases List.mem_append.1 hv with hv | hv
      · exact hl3 w hwz (fun j hj ↦ hwd j (by simp [Tree.dims, hj])) v hv
      · exact hr3 w (by simp [hw, hwz])
          (fun j hj ↦ hwd j (by simp [Tree.dims, hj])) v hv

theorem diffs_length (a : ℝ) (xs : List ℝ) : (diffs a xs).length = xs.length := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => simp [diffs, ih]

/-- The algebraic result for a whole plan: the increments' vectors are orthogonal,
and the variance of each one is its time step. -/
theorem Plan.increments_spec (B : LinearMap.BilinForm ℝ V) (hB : ∀ v w, B v w = B w v)
    (e : ι → V) (he1 : ∀ i, B (e i) (e i) = 1) (he0 : ∀ i j, i ≠ j → B (e i) (e j) = 0)
    (plan : Plan ℝ ι) (hs : (0 :: plan.times).Pairwise (· < ·)) (hd : plan.dims.Nodup) :
    (plan.increments (drawNoise e)).map (fun v ↦ B v v) = diffs 0 plan.times ∧
      (plan.increments (drawNoise e)).Pairwise (fun v v' ↦ B v v' = 0) := by
  have hT : 0 < plan.T := List.rel_of_pairwise_cons hs (by simp [Plan.times])
  simp only [Plan.dims, List.nodup_append, List.nodup_cons] at hd
  obtain ⟨hdl, -, hi⟩ := hd
  obtain ⟨h1, h2, -⟩ := genVecs_spec B hB e he1 he0 plan.left 0 plan.T
    (√plan.T • e plan.i) hs hdl
    (by simp [he1, Real.mul_self_sqrt hT.le])
    (fun j hj ↦ by simp [he0 plan.i j (hi j hj plan.i List.mem_cons_self).symm])
  exact ⟨h1, h2⟩

end Algebra

/-! ### The coefficients as dual vectors -/

/-- The coordinate projection `πᵢ : x ↦ x i`, an element of the dual space ⓑ. It
stands for the draw `ξᵢ` alone, because `πᵢ ξ = ξᵢ`.

The `πᵢ` form the dual basis to the coordinate basis `eⱼ` of `Vec ι` (the unit
vectors): `πᵢ eⱼ = δᵢⱼ`.

In the previous "coordinateful" proof, this role is played by the unit vector
`Vec.unit i`, and `πᵢ x` is the dot product `Vec.unit i ⬝ᵥ x`. Here it is
literally the projection.
-/
abbrev proj (i : ι) : StrongDual ℝ (Vec ι) := ContinuousLinearMap.proj i

/-- Evaluation at the sample point `x`, as a linear map from ⓑ to ℝ: it turns a
functional into the number it stands for, given the draws `x`. (This is `x` seen as
an element of the double dual; Mathlib's name for that is `Module.Dual.eval`.) -/
def evalAt (x : Vec ι) : StrongDual ℝ (Vec ι) →ₗ[ℝ] ℝ where
  toFun L := L x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The increments of a plan, as functionals on the sample points. -/
noncomputable def Plan.coeffs (plan : Plan ℝ ι) : List (StrongDual ℝ (Vec ι)) :=
  plan.increments (drawNoise proj)

/-- The noise used in practice is the functional noise, evaluated at the draws.
By `drawNoise_map`, the right side is `drawNoise (evalAt x ∘ proj)`, and
`evalAt x ∘ proj` is `i ↦ (proj i) x = x i`, which is `x` itself. -/
theorem stdNoise_eq_map (x : Vec ι) : stdNoise x = (drawNoise proj).map (evalAt x) := by
  rw [drawNoise_map]
  rfl

/-- With the draws `x`, the plan's increments are its functionals evaluated at `x`.
This follows from `Plan.increments_map` in Pathwise.lean: `gen` commutes with linear
maps. -/
theorem Plan.increments_stdNoise (x : Vec ι) (plan : Plan ℝ ι) :
    plan.increments (stdNoise x) = plan.coeffs.map (fun L ↦ L x) := by
  rw [stdNoise_eq_map, Plan.increments_map]
  rfl

/-! ### Probability -/

open MeasureTheory ProbabilityTheory

variable [Fintype ι] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : ι → Ω → ℝ}

/--
Independent `N(0, 1)` draws, taken together, form one vector-valued
Gaussian random sample point.

The conclusion needs some sort of hypothesis on the draws beyond that
they are individually `N(0, 1)`.  The standard counterexample is:

* Let `ξ₁ ~ N(0, 1)`.
* Let `S` be a random sign, ±1 with probability ½ each, independent of `ξ₁`.
* Let `ξ₂ = S · ξ₁`, which is also Gaussian; the Gaussian distribution remains
  the same after randomly flipping signs because it is symmetric.
* Then `ξ₁ + ξ₂ = (1 + S) ξ₁` is not Gaussian.
  It is exactly 0 with probability ½, and `2ξ₁` otherwise.

Note: Mathlib defines a vector-valued random variable `X` to be Gaussian
using the abstract definition that works on any topological space, including
infinite-dimensional ones: `X` is Gaussian if `f(X)` for all continuous
linear functionals `f`.  That is why in these proofs we need to use `StrongDual`
and not the algebraic dual, even though they coincide for the finite-dimensional
cases we are concerned with.
-/
theorem hasGaussianLaw_draws (hlaw : ∀ i, HasLaw (ξ i) (gaussianReal 0 1) P)
    (hind : iIndepFun ξ P) : HasGaussianLaw (fun ω ↦ (ξ · ω)) P :=
  iIndepFun.hasGaussianLaw (fun i ↦ (hlaw i).hasGaussianLaw) hind

/-- For any random sample point `X` with finite second moments, and
linear functionals `L` and `L'`, the covariance of the random variables
`L X` and `L' X` is `B L L'`.

Here, `B` is the covariance form of the law of `X`, which comes from
`covarianceBilinDual` in Mathlib.  It will be eventually plugged in
to `B` in `genVecs_spec`.

No coordinates are involved, and neither is any particular law: `X` need not
be Gaussian, nor have independent coordinates.

`MemLp X 2 P` says that `X` has finite second moments; it also includes that `X` is
measurable (up to null sets), which is needed to take its law `P.map X`. -/
theorem covariance_strongDual [IsProbabilityMeasure P] {X : Ω → Vec ι} (hX : MemLp X 2 P)
    (L L' : StrongDual ℝ (Vec ι)) :
    cov[fun ω ↦ L (X ω), fun ω ↦ L' (X ω); P] = covarianceBilinDual (P.map X) L L' := by
  have hm := hX.aemeasurable
  rw [covarianceBilinDual_eq_covariance ((memLp_map_measure_iff (by fun_prop) hm).2 hX),
    covariance_map (by fun_prop) (by fun_prop) hm]
  rfl

/-- Each draw `ξᵢ` alone is `πᵢ` applied to `ξ`, so it inherits finite second moments. -/
theorem memLp_draw (hX : MemLp (fun ω ↦ (ξ · ω)) 2 P) (i : ι) :
    MemLp (ξ i) 2 P :=
  (proj i).comp_memLp' hX

/-- The following two lemmas together show that the projections `πᵢ` are orthonormal
for the covariance form `B`, when the draws have variance 1 and are pairwise
independent.

The conclusions are about the dual vectors `πᵢ` in ⓑ, but the hypotheses are about
the random variables `ξᵢ`. The link between the two is that `πᵢ` is the dual basis
to the coordinate basis `eⱼ` of `Vec ι`: `πᵢ eⱼ = δᵢⱼ`, or equivalently
`πᵢ x = x i` for every sample point `x`. Applied to the random sample point `ξ`,
this says `πᵢ ξ = ξᵢ`. So

```
  B πᵢ πⱼ = cov[πᵢ ξ, πⱼ ξ]  (from covariance_strongDual)
          = cov[ξᵢ, ξⱼ]      (since πᵢ is the dual basis)
```

and the hypotheses on `ξᵢ`, `ξⱼ` give the value of the last covariance. This is the
only place where the coordinates of `Vec ι` are used: the hypotheses name the
coordinates `ξᵢ`, and these lemmas translate them into facts about ⓑ. For other
dual vectors `L`, `B L L'` is not given by any hypothesis directly; it follows from
bilinearity.

Neither lemma needs a Gaussian law, only finite second moments.

The first lemma: `πᵢ` has variance 1, when `ξᵢ` does. -/
theorem covarianceBilinDual_proj_self [IsProbabilityMeasure P]
    (hX : MemLp (fun ω ↦ (ξ · ω)) 2 P) (i : ι) (hvar : Var[ξ i; P] = 1) :
    covarianceBilinDual (P.map (fun ω ↦ (ξ · ω))) (proj i) (proj i) = 1 := by
  rw [← covariance_strongDual hX]
  -- `πᵢ ξ = ξᵢ`: Lean accepts this by unfolding the definition of `proj`.
  change cov[ξ i, ξ i; P] = 1
  rw [covariance_self (memLp_draw hX i).aemeasurable, hvar]

/-- The second lemma: `πᵢ` and `πⱼ` are uncorrelated when `ξᵢ` and `ξⱼ` are
independent. After translating to `cov[ξᵢ, ξⱼ]`, this is the standard fact that
independent variables with finite second moments have covariance 0. -/
theorem covarianceBilinDual_proj_ne [IsProbabilityMeasure P]
    (hX : MemLp (fun ω ↦ (ξ · ω)) 2 P) (i j : ι) (hij : IndepFun (ξ i) (ξ j) P) :
    covarianceBilinDual (P.map (fun ω ↦ (ξ · ω))) (proj i) (proj j) = 0 := by
  rw [← covariance_strongDual hX]
  -- `πᵢ ξ = ξᵢ` and `πⱼ ξ = ξⱼ`, as in the first lemma.
  change cov[ξ i, ξ j; P] = 0
  exact hij.covariance_eq_zero (memLp_draw hX i) (memLp_draw hX j)

/-- If each draw `ξᵢ` has mean 0, then `L ξ` has mean 0: its mean is `L` applied to
the mean of `ξ`, which is the zero vector. Integrability is the only other
requirement. -/
theorem integral_strongDual (hX : Integrable (fun ω ↦ (ξ · ω)) P)
    (h0 : ∀ i, P[ξ i] = 0) (L : StrongDual ℝ (Vec ι)) :
    P[fun ω ↦ L (ξ · ω)] = 0 := by
  rw [L.integral_comp_comm hX]
  convert L.map_zero
  funext i
  rw [eval_integral (f := fun ω ↦ (ξ · ω)) (fun i ↦ (proj i).integrable_comp hX), h0]
  rfl

/-- **Layer 4.** Suppose the plan's times are increasing and start after 0, its nodes
use distinct QMC dimensions, and the draws `ξᵢ` are independent `N(0, 1)`. Then the
emitted increments are independent, and the `k`-th one is `N(0, Δtₖ)`, where
`Δtₖ` is the `k`-th step of the plan's times starting from 0.

The proof puts the earlier results together. Let `B` be the covariance form on ⓑ
of the law of `ξ` (`covarianceBilinDual`).

* From the hypothesis of `N(0, 1)`, it first extracts the weaker facts the lemmas need:
  `ξ` has finite second moments, and each `ξᵢ` has mean 0 and variance 1.
* `covarianceBilinDual_proj_self` and `covarianceBilinDual_proj_ne` show that the
  dual vectors `πᵢ` (`proj i`) are orthonormal for `B`, so they are admissible as
  `e i` in `Plan.increments_spec`.
* `Plan.increments_spec` then evaluates `B` on the plan's increments under
  `drawNoise proj`.  The plan's increments are dual vectors `c k` (`Plan.coeffs`):
  their variances `B (c k) (c k)` are the lengths of the time steps,
  and their covariances are zero.
* `Plan.increments_stdNoise` pulls the plan's increments back along `ξ`: the
  increment emitted from the real draws is `c k` evaluated at the sample point,
  `c k ξ`. Then `covariance_strongDual` says that the covariances of the random
  variables `c k ξ` are the values of `B` above.
* `hasGaussianLaw_draws` shows that `ξ` is jointly Gaussian (this uses independence
  again), so the increments, a linear image of `ξ`, are jointly Gaussian too. Being
  uncorrelated, they are therefore independent. Each one is Gaussian with mean 0
  (`integral_strongDual`) and variance `B (c k) (c k)`, the length of its time step.
-/
theorem Plan.increments_law (plan : Plan ℝ ι)
    (hs : (0 :: plan.times).Pairwise (· < ·)) (hd : plan.dims.Nodup)
    (hlaw : ∀ i, HasLaw (ξ i) (gaussianReal 0 1) P) (hind : iIndepFun ξ P) :
    iIndepFun (fun (k : Fin plan.times.length) ω ↦
        (plan.increments (stdNoise (ξ · ω))).getD k 0) P ∧
      ∀ k : Fin plan.times.length,
        HasLaw (fun ω ↦ (plan.increments (stdNoise (ξ · ω))).getD k 0)
          (gaussianReal 0 ((diffs 0 plan.times).getD k 0).toNNReal) P := by
  have hG := hasGaussianLaw_draws hlaw hind
  have := hind.isProbabilityMeasure
  -- What the lemmas above need from the draws: finite second moments, variance 1,
  -- mean 0. Here they come from the N(0, 1) law.
  have hm : MemLp (fun ω ↦ (ξ · ω)) 2 P := hG.memLp_two
  have hvar1 : ∀ i, Var[ξ i; P] = 1 := fun i ↦ by
    rw [(hlaw i).variance_eq, variance_id_gaussianReal]; simp
  have h0 : ∀ i, P[ξ i] = 0 := fun i ↦ by
    rw [(hlaw i).integral_eq, integral_id_gaussianReal]
  -- The covariance form on ⓑ, and the algebra applied to it.
  let B := covarianceBilinDual (P.map (fun ω ↦ (ξ · ω)))
  obtain ⟨h1, h2⟩ := plan.increments_spec B.toBilinForm (covarianceBilinDual_comm (μ := _))
    proj (fun i ↦ covarianceBilinDual_proj_self hm i (hvar1 i))
    (fun i j hij ↦ covarianceBilinDual_proj_ne hm i j (hind.indepFun hij))
    hs hd
  change plan.coeffs.map _ = _ at h1
  change plan.coeffs.Pairwise _ at h2
  have hlen : plan.coeffs.length = plan.times.length := by
    simpa [diffs_length] using congrArg List.length h1
  -- The functional of the `k`-th increment.
  let c : Fin plan.times.length → StrongDual ℝ (Vec ι) := fun k ↦ plan.coeffs[k]
  have hX : ∀ (k : Fin plan.times.length) ω,
      (plan.increments (stdNoise (ξ · ω))).getD k 0 = c k (ξ · ω) := by
    intro k ω
    rw [Plan.increments_stdNoise, List.getD_eq_getElem _ _ (by simp [hlen])]
    simp [c]
  have horth : ∀ j k : Fin plan.times.length, j ≠ k → B (c j) (c k) = 0 := by
    intro j k hjk
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjk) with h | h
    · exact List.pairwise_iff_getElem.1 h2 j k _ _ h
    · rw [covarianceBilinDual_comm]; exact List.pairwise_iff_getElem.1 h2 k j _ _ h
  have hvar : ∀ k : Fin plan.times.length, B (c k) (c k) = (diffs 0 plan.times).getD k 0 := by
    intro k
    rw [← h1, List.getD_eq_getElem _ _ (by simp [hlen])]
    simp [c]
  simp only [hX]
  -- The increments together are a continuous linear image of `ξ`, so jointly Gaussian.
  have hGc : HasGaussianLaw (fun ω k ↦ c k (ξ · ω)) P :=
    hG.map (ContinuousLinearMap.pi c)
  refine ⟨hGc.iIndepFun_of_covariance_eq_zero fun j k hjk ↦ ?_, fun k ↦ ⟨by fun_prop, ?_⟩⟩
  · rw [covariance_strongDual hG.memLp_two, horth j k hjk]
  · rw [(hGc.eval k).map_eq_gaussianReal, integral_strongDual (hm.integrable (by norm_num)) h0,
      ← covariance_self (by fun_prop), covariance_strongDual hG.memLp_two, hvar]

end BrownianBridge
