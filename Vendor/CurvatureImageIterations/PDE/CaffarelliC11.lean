module

public import CurvatureImageIterations.PDE.CaffarelliStrictConvex
public import ExtraPaperLib.Analysis.PDE.MongeAmpere.ConstantDetApproximation
public import ExtraPaperLib.Analysis.PDE.MongeAmpere.ConstantRhsPogorelov
public import ExtraPaperLib.Analysis.PDE.MongeAmpere.GradientSmoothBootstrap
public import ExtraPaperLib.Analysis.PDE.MongeAmpere.Sb.ConvexDomain
public import ExtraPaperLib.Analysis.PDE.MongeAmpere.Sb.DirichletExistence
public import ExtraPaperLib.Geometry.AffineDifferentialGeometry.ChengYauClassification.InteriorThirdOrder
public import ExtraPaperLib.Geometry.AffineDifferentialGeometry.ChengYauClassification.SchauderBootstrap
public import TauCeti.Analysis.Calculus.BumpFunction.Convolution
public import ExtraTauCeti.Analysis.Convex.AffineNormalization
public import ExtraTauCeti.Analysis.Convex.MongeAmpere.Comparison
public import ExtraTauCeti.Analysis.Convex.MongeAmpere.Section
public import TauCeti.Analysis.Holder.Interpolation
public import TauCeti.Analysis.PDE.Regularity.Hessian.Schauder.Scaled
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.Matrix.Spectrum

public import TauCeti.Analysis.Calculus.SecondDerivative
public import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
public import TauCeti.Analysis.Calculus.Morse.Linearization
public import TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

/-!
# Caffarelli Interior `C^{1,1}` Regularity via Affine Renormalization

Using the strict convexity and global `C¹` regularity proved in `CaffarelliStrictConvex.lean`,
together with the smooth constant-determinant Dirichlet solver (`DirichletExistence.lean`,
`ConstantDetApproximation.lean`), Pogorelov/Calabi interior `C²`/`C³` estimates
(`ConstantRhsPogorelov.lean`), and scaled interior Schauder estimates (`Scaled.lean`), this module
proves unconditionally that for any `1 ≤ m` and any convex body `L ∈ 𝒦_o` in `ℝ^{m+1}` whose
curvature function `f_L` is positive and locally Lipschitz in gnomonic charts (in particular, any
solution of the `L_p` Minkowski equation `h_L^{1-p} f_L = c`):

1. **Smooth uniformly convex inner approximation** (`exists_uniformlyConvex_inner_approx`):
   every normalized open convex set `ball 0 r₀ ⊆ Ω ⊆ ball 0 1` admits a `C^∞` uniformly convex
   inner approximation `(1 - τ) • Ω ⊆ D Subset Ω`.
2. **Linearized Schauder decay on unit balls** (`exists_const_det_ball_schauder_taylor`):
   if `h` solves `det D² h = 1` on `ball 0 1` within `M_e ≤ δ_pog` of `(1/2) ‖z‖²`, then
   `‖D² h(0) - I‖ ≤ C_hess * M_e` and the second-order Taylor remainder of `h - (1/2) ‖·‖²` is
   `≤ C_sch * M_e * ‖y‖^(5/2)`.
3. **Caffarelli unit-ball affine renormalization iteration**
   (`exists_quad_upper_of_near_quadratic_mongeAmpere`):
   if `v` is globally convex and `C¹` with `v 0 = 0`, `∇ v 0 = 0`, `|v - (1/2) ‖·‖²| ≤ δ_*` on
   `closedBall 0 1`, and `MA_v = g · vol` with `|g(z) - 1| ≤ η_* ‖z‖` on `ball 0 1`, then
   `v(y) ≤ C_q ‖y‖²` near `0`.
4. **Global `C^{1,1}` regularity** (`exists_global_lipschitz_grad_gnomonicSupportFn`):
   for every orthogonal `Q`, `∇ (gnomonicSupportFn L Q)` is globally Lipschitz on `E m`.
-/

open scoped RealInnerProductSpace Pointwise Topology ENNReal NNReal ContDiff Gradient Matrix
  Matrix.Norms.Operator Convolution Classical
open Set Metric Filter MeasureTheory InnerProductSpace

namespace CurvatureImageIterations

noncomputable section

/-! ### Section 1: Symmetric Positive-Definite Inverse Square Root & Adjugate Segment Ellipticity -/

section LinearAlgebraHelpers

variable {d : ℕ}

local notation "Ed" => EuclideanSpace ℝ (Fin (d + 1))

/-- Every symmetric positive-definite `A : Ed →L[ℝ] Ed` with `lam * ‖v‖² ≤ ⟪A v, v⟫ ≤ Lam * ‖v‖²`
and `A.det = 1` admits a symmetric continuous linear equivalence `M : Ed ≃L[ℝ] Ed` (`M = A⁻¹/²`)
satisfying `⟪A (M z), M z⟫ = ‖z‖²`, `det M = 1`, `‖M‖ ≤ lam⁻¹/²`, `‖M.symm‖ ≤ Lam¹/²`, and if
`‖A - id‖ ≤ 1/2` then `‖M - id‖ ≤ ‖A - id‖` and `‖M.symm - id‖ ≤ ‖A - id‖`. -/
lemma exists_invSqrt_of_symm_posDef {A : Ed →L[ℝ] Ed} {lam Lam : ℝ}
    (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (hsymm : ∀ v w : Ed, ⟪A v, w⟫ = ⟪v, A w⟫)
    (hquad : ∀ v : Ed, lam * ‖v‖ ^ 2 ≤ ⟪A v, v⟫ ∧ ⟪A v, v⟫ ≤ Lam * ‖v‖ ^ 2)
    (hdet : A.det = 1) :
    ∃ M : Ed ≃L[ℝ] Ed,
      (∀ v w : Ed, ⟪M v, w⟫ = ⟪v, M w⟫) ∧
      (∀ z : Ed, ⟪A (M z), M z⟫ = ‖z‖ ^ 2) ∧
      LinearMap.det (M.toLinearEquiv : Ed →ₗ[ℝ] Ed) = 1 ∧
      ‖(M : Ed →L[ℝ] Ed)‖ ≤ (Real.sqrt lam)⁻¹ ∧
      ‖(M.symm : Ed →L[ℝ] Ed)‖ ≤ Real.sqrt Lam ∧
      (‖A - ContinuousLinearMap.id ℝ Ed‖ ≤ 1 / 2 →
        ‖(M : Ed →L[ℝ] Ed) - ContinuousLinearMap.id ℝ Ed‖ ≤ ‖A - ContinuousLinearMap.id ℝ Ed‖ ∧
        ‖(M.symm : Ed →L[ℝ] Ed) - ContinuousLinearMap.id ℝ Ed‖ ≤
          ‖A - ContinuousLinearMap.id ℝ Ed‖) := by
  let b0 := EuclideanSpace.basisFun (Fin (d + 1)) ℝ
  let mat : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
    LinearMap.toMatrix b0.toBasis b0.toBasis A.toLinearMap
  have hmat_apply : ∀ i j, mat i j = ⟪b0 i, A (b0 j)⟫ := fun i j => by
    simp only [mat, LinearMap.toMatrix_apply, b0, EuclideanSpace.basisFun_apply,
      ContinuousLinearMap.coe_coe]
    rw [PiLp.inner_apply]
    simp [Finset.sum_ite_eq']
  have hmat_herm : mat.IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, hmat_apply]
    rw [← hsymm, real_inner_comm]
  let eb : OrthonormalBasis (Fin (d + 1)) ℝ Ed := hmat_herm.eigenvectorBasis
  have heb1 : ∀ i, ⟪eb i, eb i⟫ = 1 := fun i => by
    rw [real_inner_self_eq_norm_sq, eb.orthonormal.1 i, one_pow]
  have heb0 : ∀ {i j}, i ≠ j → ⟪eb i, eb j⟫ = 0 := fun h => eb.orthonormal.2 h
  let μ : Fin (d + 1) → ℝ := hmat_herm.eigenvalues
  have hA_eb : ∀ i : Fin (d + 1), A (eb i) = μ i • eb i := fun i => by
    have hmv := hmat_herm.mulVec_eigenvectorBasis i
    ext j
    have hj := congrFun hmv j
    have hAx : (A (eb i)) j = (mat *ᵥ (eb i).ofLp) j := by
      rw [Matrix.mulVec, dotProduct]
      have hcoord : (A (eb i)) j = ⟪b0 j, A (eb i)⟫ := by
        rw [PiLp.inner_apply]; simp [b0, Finset.sum_ite_eq']
      rw [hcoord]
      conv_lhs => rw [← b0.sum_repr' (eb i)]
      rw [map_sum, inner_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, real_inner_smul_right, hmat_apply]
      have hk : ⟪b0 k, eb i⟫ = (eb i).ofLp k := by
        rw [PiLp.inner_apply]; simp [b0, Finset.sum_ite_eq']
      rw [hk]; ring
    simpa [hAx, μ, eb, Pi.smul_apply, smul_eq_mul] using hj
  have hμ_bnd : ∀ i, lam ≤ μ i ∧ μ i ≤ Lam := fun i => by
    have h1 := hquad (eb i)
    have hnorm : ‖eb i‖ = 1 := eb.orthonormal.1 i
    rw [hA_eb i, real_inner_smul_left, real_inner_self_eq_norm_sq, hnorm, one_pow, mul_one,
      mul_one, mul_one] at h1
    exact h1
  have hμ_pos : ∀ i, 0 < μ i := fun i => hlam.trans_le (hμ_bnd i).1
  have hprod_μ : ∏ i : Fin (d + 1), μ i = 1 := by
    have h1 : mat.det = ∏ i : Fin (d + 1), μ i := hmat_herm.det_eq_prod_eigenvalues
    have h2 : mat.det = A.det := LinearMap.det_toMatrix b0.toBasis A.toLinearMap
    linarith
  let f : Ed →ₗ[ℝ] Ed :=
    { toFun := fun v => ∑ i : Fin (d + 1), ((Real.sqrt (μ i))⁻¹ * ⟪eb i, v⟫) • eb i
      map_add' := fun v w => by
        simp only [inner_add_right, mul_add, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        simp only [real_inner_smul_right, RingHom.id_apply, Finset.smul_sum, smul_smul]
        refine Finset.sum_congr rfl fun i _ => ?_; congr 1; ring }
  let g : Ed →ₗ[ℝ] Ed :=
    { toFun := fun v => ∑ i : Fin (d + 1), (Real.sqrt (μ i) * ⟪eb i, v⟫) • eb i
      map_add' := fun v w => by
        simp only [inner_add_right, mul_add, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        simp only [real_inner_smul_right, RingHom.id_apply, Finset.smul_sum, smul_smul]
        refine Finset.sum_congr rfl fun i _ => ?_; congr 1; ring }
  have hfg : ∀ v : Ed, f (g v) = v := fun v => by
    have hinner : ∀ i, ⟪eb i, g v⟫ = Real.sqrt (μ i) * ⟪eb i, v⟫ := fun i => by
      simp only [g, LinearMap.coe_mk, AddHom.coe_mk, inner_sum, real_inner_smul_right]
      rw [Finset.sum_eq_single i]
      · rw [heb1, mul_one]
      · intro j _ hji; rw [heb0 hji.symm, mul_zero]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    simp only [f, LinearMap.coe_mk, AddHom.coe_mk, hinner]
    have hcancel : ∀ i, ((Real.sqrt (μ i))⁻¹ * (Real.sqrt (μ i) * ⟪eb i, v⟫)) • eb i =
        ⟪eb i, v⟫ • eb i := fun i => by
      rw [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr (hμ_pos i)).ne', one_mul]
    simp_rw [hcancel]
    exact eb.sum_repr' v
  have hgf : ∀ v : Ed, g (f v) = v := fun v => by
    have hinner : ∀ i, ⟪eb i, f v⟫ = (Real.sqrt (μ i))⁻¹ * ⟪eb i, v⟫ := fun i => by
      simp only [f, LinearMap.coe_mk, AddHom.coe_mk, inner_sum, real_inner_smul_right]
      rw [Finset.sum_eq_single i]
      · rw [heb1, mul_one]
      · intro j _ hji; rw [heb0 hji.symm, mul_zero]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    simp only [g, LinearMap.coe_mk, AddHom.coe_mk, hinner]
    have hcancel : ∀ i, (Real.sqrt (μ i) * ((Real.sqrt (μ i))⁻¹ * ⟪eb i, v⟫)) • eb i =
        ⟪eb i, v⟫ • eb i := fun i => by
      rw [← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr (hμ_pos i)).ne', one_mul]
    simp_rw [hcancel]
    exact eb.sum_repr' v
  let M : Ed ≃L[ℝ] Ed := (LinearEquiv.ofLinearMap f g (LinearMap.ext hfg) (LinearMap.ext hgf)).toContinuousLinearEquiv
  have hM_apply : ∀ v, M v = ∑ i, ((Real.sqrt (μ i))⁻¹ * ⟪eb i, v⟫) • eb i := fun _ => rfl
  have hMsymm_apply : ∀ v, M.symm v = ∑ i, (Real.sqrt (μ i) * ⟪eb i, v⟫) • eb i := fun _ => rfl
  have hnorm_diag : ∀ (c : Fin (d + 1) → ℝ) (v : Ed),
      ‖∑ i : Fin (d + 1), (c i * ⟪eb i, v⟫) • eb i‖ ^ 2 = ∑ i, (c i * ⟪eb i, v⟫) ^ 2 := fun c v => by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum, Finset.sum_eq_single i]
    · rw [real_inner_smul_left, real_inner_smul_right, heb1]; ring
    · intro j _ hji; rw [real_inner_smul_left, real_inner_smul_right, heb0 hji.symm]; ring
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hnorm_v : ∀ v : Ed, ∑ i : Fin (d + 1), ⟪eb i, v⟫ ^ 2 = ‖v‖ ^ 2 := fun v => by
    have h1 := eb.sum_sq_norm_inner_right v
    simpa [Real.norm_eq_abs, sq_abs] using h1
  refine ⟨M, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Symmetry of `M`.
    intro v w
    rw [hM_apply, hM_apply, sum_inner]
    have hL : ∑ i, ⟪((Real.sqrt (μ i))⁻¹ * ⟪eb i, v⟫) • eb i, w⟫ =
        ∑ i, (Real.sqrt (μ i))⁻¹ * ⟪eb i, v⟫ * ⟪eb i, w⟫ :=
      Finset.sum_congr rfl fun i _ => by rw [real_inner_smul_left]
    rw [hL, inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_right, real_inner_comm (eb i) v]; ring
  · -- `⟪A (M z), M z⟫ = ‖z‖²`.
    intro z
    rw [hM_apply, map_sum]
    have hAM : ∑ i, A (((Real.sqrt (μ i))⁻¹ * ⟪eb i, z⟫) • eb i) =
        ∑ i, (Real.sqrt (μ i) * ⟪eb i, z⟫) • eb i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, hA_eb i, smul_smul]
      congr 1
      have hsq : Real.sqrt (μ i) ^ 2 = μ i := Real.sq_sqrt (hμ_pos i).le
      have hne : Real.sqrt (μ i) ≠ 0 := (Real.sqrt_pos.mpr (hμ_pos i)).ne'
      calc ((Real.sqrt (μ i))⁻¹ * ⟪eb i, z⟫) * μ i
          = ((Real.sqrt (μ i))⁻¹ * ⟪eb i, z⟫) * Real.sqrt (μ i) ^ 2 := by rw [hsq]
        _ = Real.sqrt (μ i) * ⟪eb i, z⟫ := by field_simp [hne]
    rw [hAM, sum_inner]
    calc ∑ i, ⟪(Real.sqrt (μ i) * ⟪eb i, z⟫) • eb i, ∑ j, ((Real.sqrt (μ j))⁻¹ * ⟪eb j, z⟫) • eb j⟫
        = ∑ i, ⟪eb i, z⟫ ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [inner_sum, Finset.sum_eq_single i]
          · rw [real_inner_smul_left, real_inner_smul_right, heb1, mul_one]
            have hne : Real.sqrt (μ i) ≠ 0 := (Real.sqrt_pos.mpr (hμ_pos i)).ne'
            field_simp [hne]
          · intro j _ hji
            rw [real_inner_smul_left, real_inner_smul_right, heb0 hji.symm]; ring
          · intro hi; exact (hi (Finset.mem_univ i)).elim
      _ = ‖z‖ ^ 2 := hnorm_v z
  · -- `det M = 1`.
    rw [← LinearMap.det_toMatrix eb.toBasis]
    have hdiag : LinearMap.toMatrix eb.toBasis eb.toBasis (M.toLinearEquiv : Ed →ₗ[ℝ] Ed) =
        Matrix.diagonal (fun i => (Real.sqrt (μ i))⁻¹) := by
      ext i j
      rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
      change eb.repr (M (eb j)) i = _
      rw [eb.repr_apply_apply, hM_apply, inner_sum]
      by_cases hij : i = j
      · subst hij
        rw [Finset.sum_eq_single i]
        · rw [real_inner_smul_right, heb1]; simp
        · intro k _ hki; rw [real_inner_smul_right, heb0 hki.symm]; ring
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      · simp only [hij, ↓reduceIte]
        rw [Finset.sum_eq_zero]
        intro k _
        rw [real_inner_smul_right]
        by_cases hki : k = i
        · subst hki; rw [heb0 hij, mul_zero, zero_mul]
        · rw [heb0 (Ne.symm hki), mul_zero]
    rw [hdiag, Matrix.det_diagonal, Finset.prod_inv_distrib, ← Real.sqrt_prod _ (fun i _ => (hμ_pos i).le),
      hprod_μ, Real.sqrt_one, inv_one]
  · -- `‖M‖ ≤ (√lam)⁻¹`.
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have hsq : ‖M v‖ ^ 2 ≤ ((Real.sqrt lam)⁻¹ * ‖v‖) ^ 2 := by
      rw [hM_apply, hnorm_diag, mul_pow, inv_pow, Real.sq_sqrt hlam.le, ← hnorm_v v, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [mul_pow, inv_pow, Real.sq_sqrt (hμ_pos i).le]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hlam (hμ_bnd i).1) (sq_nonneg _)
    have h1 := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at h1
  · -- `‖M.symm‖ ≤ √Lam`.
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg Lam) fun v => ?_
    have hLam_pos : 0 < Lam := hlam.trans_le hLam
    have hsq : ‖M.symm v‖ ^ 2 ≤ (Real.sqrt Lam * ‖v‖) ^ 2 := by
      rw [hMsymm_apply, hnorm_diag, mul_pow, Real.sq_sqrt hLam_pos.le, ← hnorm_v v, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [mul_pow, Real.sq_sqrt (hμ_pos i).le]
      exact mul_le_mul_of_nonneg_right (hμ_bnd i).2 (sq_nonneg _)
    have h1 := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at h1
  · -- Perturbation bounds when `‖A - id‖ ≤ 1/2`.
    intro hA_close
    set δ := ‖A - ContinuousLinearMap.id ℝ Ed‖
    have hμ_sub : ∀ i, |μ i - 1| ≤ δ := fun i => by
      have h1 : (A - ContinuousLinearMap.id ℝ Ed) (eb i) = (μ i - 1) • eb i := by
        simp [hA_eb i, sub_smul]
      have h2 := (A - ContinuousLinearMap.id ℝ Ed).le_opNorm (eb i)
      rw [h1, norm_smul, Real.norm_eq_abs, eb.orthonormal.1 i, mul_one, mul_one] at h2
      exact h2
    have hμ_ge_half : ∀ i, 1 / 2 ≤ μ i := fun i => by
      have := (abs_le.1 (hμ_sub i)).1; linarith
    have hsub_apply : ∀ (c : Fin (d + 1) → ℝ) (T : Ed →L[ℝ] Ed),
        (∀ v, T v = ∑ i, (c i * ⟪eb i, v⟫) • eb i) →
        (∀ i, |c i - 1| ≤ δ) →
        ‖T - ContinuousLinearMap.id ℝ Ed‖ ≤ δ := fun c T hT hc => by
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
      have hdiff : (T - ContinuousLinearMap.id ℝ Ed) v =
          ∑ i, ((c i - 1) * ⟪eb i, v⟫) • eb i := by
        change T v - v = _
        rw [hT v]
        conv_lhs => rhs; rw [← eb.sum_repr' v]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [sub_mul, one_mul, sub_smul]
      have hsq : ‖(T - ContinuousLinearMap.id ℝ Ed) v‖ ^ 2 ≤ (δ * ‖v‖) ^ 2 := by
        rw [hdiff, hnorm_diag, mul_pow, ← hnorm_v v, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [mul_pow]
        have hci : (c i - 1) ^ 2 ≤ δ ^ 2 := by
          rw [← sq_abs (c i - 1)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hc i) 2
        exact mul_le_mul_of_nonneg_right hci (sq_nonneg _)
      have h1 := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _))] at h1
    refine ⟨hsub_apply _ M hM_apply fun i => ?_, hsub_apply _ M.symm hMsymm_apply fun i => ?_⟩
    · -- `|(√μ)⁻¹ - 1| ≤ |μ - 1| ≤ δ` when `μ ≥ 1/2`.
      have hsq_pos : 0 < Real.sqrt (μ i) := Real.sqrt_pos.mpr (hμ_pos i)
      have hge : 1 / 2 ≤ Real.sqrt (μ i) := by
        have h1 : (1 / 2 : ℝ) ^ 2 ≤ μ i := by linarith [hμ_ge_half i]
        have h2 := Real.sqrt_le_sqrt h1
        rwa [Real.sqrt_sq (by norm_num)] at h2
      have hiden : (Real.sqrt (μ i))⁻¹ - 1 = (1 - μ i) / (Real.sqrt (μ i) * (1 + Real.sqrt (μ i))) := by
        have h1 : Real.sqrt (μ i) * Real.sqrt (μ i) = μ i := Real.mul_self_sqrt (hμ_pos i).le
        have h2 : 1 + Real.sqrt (μ i) ≠ 0 := by positivity
        field_simp [hsq_pos.ne', h2]; linarith
      have hden_pos : 0 < Real.sqrt (μ i) * (1 + Real.sqrt (μ i)) := mul_pos hsq_pos (by linarith)
      have hden_ge : 1 ≤ Real.sqrt (μ i) * (1 + Real.sqrt (μ i)) := by
        have h1 : 1 / 2 ≤ μ i := hμ_ge_half i
        have hsq : Real.sqrt (μ i) ^ 2 = μ i := Real.sq_sqrt (hμ_pos i).le
        nlinarith [hge, hsq]
      rw [hiden, abs_div, abs_of_pos hden_pos, abs_sub_comm]
      exact (div_le_self (abs_nonneg _) hden_ge).trans (hμ_sub i)
    · -- `|√μ - 1| ≤ |μ - 1| ≤ δ` when `μ ≥ 1/2`.
      have hsq_pos : 0 < Real.sqrt (μ i) := Real.sqrt_pos.mpr (hμ_pos i)
      have hiden : Real.sqrt (μ i) - 1 = (μ i - 1) / (Real.sqrt (μ i) + 1) := by
        have h1 : Real.sqrt (μ i) * Real.sqrt (μ i) = μ i := Real.mul_self_sqrt (hμ_pos i).le
        have h2 : Real.sqrt (μ i) + 1 ≠ 0 := by positivity
        field_simp [h2]; linarith
      have hden_pos : 0 < Real.sqrt (μ i) + 1 := by linarith
      rw [hiden, abs_div, abs_of_pos hden_pos]
      exact (div_le_self (abs_nonneg _) (by linarith)).trans (hμ_sub i)

/-- Matrix entry projection as a continuous linear map. -/
private def matrixEntryCLM (i j : Fin (d + 1)) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ →L[ℝ] ℝ :=
  ({ toFun := fun M => M i j
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl } : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ →ₗ[ℝ] ℝ).toContinuousLinearMap

lemma linfty_opNorm_le_of_entry_le
    {A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hA : ∀ i j, ‖A i j‖ ≤ C) :
    ‖A‖ ≤ ((d : ℝ) + 1) * C := by
  rw [Matrix.linfty_opNorm_def]
  have hle : (Finset.univ.sup fun i : Fin (d + 1) => ∑ j : Fin (d + 1), ‖A i j‖₊) ≤
      ((d + 1 : ℕ) : ℝ≥0) * C.toNNReal := by
    refine Finset.sup_le fun i _ => ?_
    calc ∑ j : Fin (d + 1), ‖A i j‖₊
        ≤ ∑ _j : Fin (d + 1), C.toNNReal := Finset.sum_le_sum fun j _ => by
            rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hC]; exact hA i j
      _ = ((d + 1 : ℕ) : ℝ≥0) * C.toNNReal := by simp
  have hcast : (((Finset.univ.sup fun i : Fin (d + 1) =>
      ∑ j : Fin (d + 1), ‖A i j‖₊) : ℝ≥0) : ℝ) ≤
      ((((d + 1 : ℕ) : ℝ≥0) * C.toNNReal : ℝ≥0) : ℝ) := by exact_mod_cast hle
  simpa [Real.coe_toNNReal _ hC] using hcast

lemma exists_lipschitzOnWith_adjugate_entry (B : ℝ) (i j : Fin (d + 1)) :
    ∃ L : ℝ≥0, LipschitzOnWith L
      (fun M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ => M.adjugate i j)
      (closedBall 0 B) := by
  have hcd : ContDiff ℝ 1 (fun M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ => M.adjugate i j) := by
    have hfun : (fun M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ => M.adjugate i j) =
        fun M => ∑ σ : Equiv.Perm (Fin (d + 1)),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) •
            ∏ p : Fin (d + 1), if σ p = j then Pi.single i (1 : ℝ) p else M (σ p) p := by
      funext M
      rw [Matrix.adjugate_apply, Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => ?_
      simp only [Units.smul_def, zsmul_eq_mul]
      congr 1
      refine Finset.prod_congr rfl fun p _ => ?_
      by_cases hp : σ p = j
      · simp [hp]
      · simp [hp, Matrix.updateRow_ne]
    rw [hfun]
    refine ContDiff.sum fun σ _ => ContDiff.const_smul _ (contDiff_prod
      (f := fun p (M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) =>
        if σ p = j then Pi.single i (1 : ℝ) p else M (σ p) p) fun p _ => ?_)
    by_cases hp : σ p = j
    · simp only [hp, ite_true]; exact contDiff_const
    · simp only [hp, ite_false]
      exact (matrixEntryCLM (d := d) (σ p) p).contDiff
  obtain ⟨L, hL⟩ :=
    (isCompact_closedBall (0 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
      B).exists_bound_of_continuousOn (hcd.continuous_fderiv one_ne_zero).continuousOn
  refine ⟨L.toNNReal, (convex_closedBall 0 B).lipschitzOnWith_of_nnNorm_fderiv_le
    (fun M _ => hcd.differentiable one_ne_zero M) fun M hM => ?_⟩
  rw [← NNReal.coe_le_coe, coe_nnNorm]
  exact (hL M hM).trans (Real.le_coe_toNNReal L)

lemma continuous_adjugate_segment_entry
    (A₀ A₁ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (i j : Fin (d + 1)) :
    Continuous (fun t : ℝ => ((1 - t) • A₀ + t • A₁).adjugate i j) := by
  have hM_cont : Continuous (fun t : ℝ => (1 - t) • A₀ + t • A₁) :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hfun : (fun t : ℝ => ((1 - t) • A₀ + t • A₁).adjugate i j) =
      fun t => (((1 - t) • A₀ + t • A₁).updateRow j (Pi.single i (1 : ℝ))).det :=
    funext fun t => Matrix.adjugate_apply _ i j
  rw [hfun]
  refine Continuous.matrix_det (continuous_matrix fun a b => ?_)
  by_cases ha : a = j
  · subst ha; simpa [Matrix.updateRow_self] using continuous_const
  · simp only [Matrix.updateRow_ne ha]
    exact (continuous_apply_apply a b).comp hM_cont

/-- Fundamental theorem of calculus for `det` along the segment `(1 - t) A₀ + t A₁` between
symmetric matrices. -/
lemma adjugate_segment_det_sub
    {A₀ A₁ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (hA₀ : A₀.IsHermitian) (hA₁ : A₁.IsHermitian) :
    A₁.det - A₀.det =
      ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
        (∫ t in (0 : ℝ)..1, ((1 - t) • A₀ + t • A₁).adjugate i j) * (A₁ i j - A₀ i j) := by
  let M : ℝ → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := fun t => (1 - t) • A₀ + t • A₁
  have hadj_c : ∀ i j, Continuous (fun t : ℝ => (M t).adjugate i j) :=
    fun i j => continuous_adjugate_segment_entry A₀ A₁ i j
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => (M s).det) (Matrix.trace ((M t).adjugate * (A₁ - A₀))) t := by
    intro t _
    have hM_d : HasDerivAt M (A₁ - A₀) t := by
      have h12 : HasDerivAt (fun s : ℝ => (1 - s) • A₀ + s • A₁)
          ((0 - 1 : ℝ) • A₀ + (1 : ℝ) • A₁) t :=
        (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).smul_const A₀).add
          ((hasDerivAt_id' t).smul_const A₁)
      have hval : (0 - 1 : ℝ) • A₀ + (1 : ℝ) • A₁ = A₁ - A₀ := by module
      rwa [hval] at h12
    have hd : HasDerivAt (fun s : ℝ => (M s).det) ((fderiv ℝ Matrix.det (M t)) (A₁ - A₀)) t :=
      (Matrix.differentiable_det (M t)).hasFDerivAt.comp_hasDerivAt t hM_d
    have hjac := Matrix.fderiv_det_apply_adjugate (𝕜 := ℝ) (M t) (A₁ - A₀)
    rwa [hjac] at hd
  have hcont : ContinuousOn (fun t : ℝ => Matrix.trace ((M t).adjugate * (A₁ - A₀))) (uIcc 0 1) := by
    have hc : Continuous (fun t : ℝ =>
        ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), (M t).adjugate i j * (A₁ - A₀) j i) :=
      continuous_finsetSum Finset.univ fun i _ =>
        continuous_finsetSum Finset.univ fun j _ => (hadj_c i j).mul continuous_const
    exact hc.continuousOn.congr fun _ _ => by simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  have hM1 : (M 1).det = A₁.det := by simp [M]
  have hM0 : (M 0).det = A₀.det := by simp [M]
  rw [hM1, hM0] at hftc
  rw [← hftc]
  have htrace_eq : ∀ t : ℝ, Matrix.trace ((M t).adjugate * (A₁ - A₀)) =
      ∑ i, ∑ j, (M t).adjugate i j * (A₁ i j - A₀ i j) := fun t => by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.sub_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have h1 : A₁ j i = A₁ i j := by
      simpa [Matrix.conjTranspose_apply, star_trivial] using congrFun (congrFun hA₁ i) j
    have h0 : A₀ j i = A₀ i j := by
      simpa [Matrix.conjTranspose_apply, star_trivial] using congrFun (congrFun hA₀ i) j
    rw [h1, h0]
  simp_rw [htrace_eq]
  have hci : ∀ i : Fin (d + 1), Continuous (fun y : ℝ =>
      ∑ j : Fin (d + 1), (M y).adjugate i j * (A₁ i j - A₀ i j)) :=
    fun i => continuous_finsetSum Finset.univ fun j _ => (hadj_c i j).mul continuous_const
  rw [intervalIntegral.integral_finsetSum (s := Finset.univ)
    (f := fun i y => ∑ j : Fin (d + 1), (M y).adjugate i j * (A₁ i j - A₀ i j))
    fun i _ => (hci i).intervalIntegrable 0 1]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_finsetSum (s := Finset.univ)
    (f := fun j y => (M y).adjugate i j * (A₁ i j - A₀ i j))
    fun j _ => ((hadj_c i j).mul continuous_const).intervalIntegrable 0 1]
  exact Finset.sum_congr rfl fun j _ => intervalIntegral.integral_mul_const _ _

/-- Ellipticity bounds for the adjugate of a symmetric positive-definite matrix. -/
lemma adjugate_elliptic_of_isHermitian
    {A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} {lam₀ Lam₀ : ℝ}
    (hlam₀ : 0 < lam₀) (hLam₀ : lam₀ ≤ Lam₀) (hA : A.IsHermitian)
    (hlo : ∀ ξ : Ed, lam₀ * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ)
    (hhi : ∀ ξ : Ed, A.toQuadraticForm' ξ ≤ Lam₀ * ‖ξ‖ ^ 2) :
    (∀ ξ : Ed, (lam₀ ^ (d + 1) / Lam₀) * ‖ξ‖ ^ 2 ≤ A.adjugate.toQuadraticForm' ξ) ∧
    (∀ η ξ : Ed, |η.ofLp ⬝ᵥ (A.adjugate *ᵥ ξ.ofLp)| ≤ (Lam₀ ^ (d + 1) / lam₀) * ‖η‖ * ‖ξ‖) := by
  have hLam₀_pos : 0 < Lam₀ := hlam₀.trans_le hLam₀
  let eb := hA.eigenvectorBasis
  let μ := hA.eigenvalues
  have hμ_bnd : ∀ i, lam₀ ≤ μ i ∧ μ i ≤ Lam₀ := fun i => by
    have hnorm : ‖eb i‖ = 1 := eb.orthonormal.1 i
    have hq : A.toQuadraticForm' (eb i) = μ i := by
      rw [Matrix.toQuadraticForm'_apply, hA.mulVec_eigenvectorBasis i, dotProduct_smul, smul_eq_mul]
      have hdot : (eb i).ofLp ⬝ᵥ (eb i).ofLp = 1 := by
        have h1 : ⟪eb i, eb i⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hnorm, one_pow]
        rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h1
      rw [hdot, mul_one]
    have h1 := hlo (eb i); have h2 := hhi (eb i)
    rw [hq, hnorm, one_pow, mul_one] at h1 h2
    exact ⟨h1, h2⟩
  have hμ_pos : ∀ i, 0 < μ i := fun i => hlam₀.trans_le (hμ_bnd i).1
  have hdet_eq : A.det = ∏ i, μ i := hA.det_eq_prod_eigenvalues
  have hdet_pos : 0 < A.det := by rw [hdet_eq]; exact Finset.prod_pos fun i _ => hμ_pos i
  have hdet_lo : lam₀ ^ (d + 1) ≤ A.det := by
    rw [hdet_eq]
    calc lam₀ ^ (d + 1) = ∏ _i : Fin (d + 1), lam₀ := by simp
      _ ≤ ∏ i : Fin (d + 1), μ i := by
          gcongr with i _
          exact (hμ_bnd i).1
  have hdet_hi : A.det ≤ Lam₀ ^ (d + 1) := by
    rw [hdet_eq]
    have h : ∀ s : Finset (Fin (d + 1)), ∏ i ∈ s, μ i ≤ Lam₀ ^ s.card := fun s => by
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        rw [Finset.prod_cons, Finset.card_cons, pow_succ']
        exact mul_le_mul (hμ_bnd a).2 ih (Finset.prod_nonneg fun i _ => (hμ_pos i).le)
          (hlam₀.trans_le hLam₀).le
    simpa using h Finset.univ
  have hadj_mulVec : ∀ i, A.adjugate *ᵥ (eb i).ofLp = (A.det / μ i) • (eb i).ofLp := fun i => by
    have h1 : A.adjugate *ᵥ (A *ᵥ (eb i).ofLp) = A.det • (eb i).ofLp := by
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [hA.mulVec_eigenvectorBasis i, Matrix.mulVec_smul] at h1
    have h2 := congrArg (fun v => (μ i)⁻¹ • v) h1
    have hμ_ne : hA.eigenvalues i ≠ 0 := (hμ_pos i).ne'
    dsimp only [μ, eb] at h2 ⊢
    simp only [smul_smul, inv_mul_cancel₀ hμ_ne, one_smul] at h2
    simpa [div_eq_inv_mul] using h2
  have hbilin : ∀ η ξ : Ed, η.ofLp ⬝ᵥ (A.adjugate *ᵥ ξ.ofLp) =
      ∑ i, (A.det / μ i) * ⟪eb i, η⟫ * ⟪eb i, ξ⟫ := fun η ξ => by
    have hξ : ξ.ofLp = ∑ i, ⟪eb i, ξ⟫ • (eb i).ofLp := by
      have := (eb.sum_repr' ξ).symm
      simpa using congrArg WithLp.ofLp this
    have hη : η.ofLp = ∑ i, ⟪eb i, η⟫ • (eb i).ofLp := by
      have := (eb.sum_repr' η).symm
      simpa using congrArg WithLp.ofLp this
    rw [hξ, Matrix.mulVec_sum]
    simp_rw [Matrix.mulVec_smul, hadj_mulVec, smul_smul]
    rw [hη, sum_dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dotProduct_sum, Finset.sum_eq_single i]
    · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      have hdot : (eb i).ofLp ⬝ᵥ (eb i).ofLp = 1 := by
        have h1 : ⟪eb i, eb i⟫ = 1 := by rw [real_inner_self_eq_norm_sq, eb.orthonormal.1 i, one_pow]
        rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h1
      rw [hdot]; ring
    · intro j _ hji
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      have hdot : (eb i).ofLp ⬝ᵥ (eb j).ofLp = 0 := by
        have h1 : ⟪eb i, eb j⟫ = 0 := eb.orthonormal.inner_eq_zero hji.symm
        rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at h1
      rw [hdot]; ring
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hnorm_sq : ∀ v : Ed, ∑ i, ⟪eb i, v⟫ ^ 2 = ‖v‖ ^ 2 := fun v => by
    simpa [Real.norm_eq_abs, sq_abs] using eb.sum_sq_norm_inner_right v
  refine ⟨fun ξ => ?_, fun η ξ => ?_⟩
  · rw [Matrix.toQuadraticForm'_apply, hbilin ξ ξ, ← hnorm_sq ξ, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hcoeff : lam₀ ^ (d + 1) / Lam₀ ≤ A.det / μ i :=
      div_le_div₀ (by positivity) hdet_lo (hμ_pos i) (hμ_bnd i).2
    have : (A.det / μ i) * ⟪eb i, ξ⟫ * ⟪eb i, ξ⟫ = (A.det / μ i) * ⟪eb i, ξ⟫ ^ 2 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
  · rw [hbilin η ξ]
    have h1 : |∑ i, (A.det / μ i) * ⟪eb i, η⟫ * ⟪eb i, ξ⟫| ≤
        (Lam₀ ^ (d + 1) / lam₀) * ∑ i, |⟪eb i, η⟫| * |⟪eb i, ξ⟫| := by
      calc |∑ i, (A.det / μ i) * ⟪eb i, η⟫ * ⟪eb i, ξ⟫|
          ≤ ∑ i, |(A.det / μ i) * ⟪eb i, η⟫ * ⟪eb i, ξ⟫| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i, (Lam₀ ^ (d + 1) / lam₀) * (|⟪eb i, η⟫| * |⟪eb i, ξ⟫|) := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [abs_mul, abs_mul, abs_of_pos (div_pos hdet_pos (hμ_pos i)), mul_assoc]
            exact mul_le_mul_of_nonneg_right
              (div_le_div₀ (by positivity) hdet_hi hlam₀ (hμ_bnd i).1) (by positivity)
        _ = (Lam₀ ^ (d + 1) / lam₀) * ∑ i, |⟪eb i, η⟫| * |⟪eb i, ξ⟫| := (Finset.mul_sum _ _ _).symm
    have hcs : ∑ i, |⟪eb i, η⟫| * |⟪eb i, ξ⟫| ≤ ‖η‖ * ‖ξ‖ := by
      have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => |⟪eb i, η⟫|) (fun i => |⟪eb i, ξ⟫|)
      simp_rw [sq_abs, hnorm_sq] at h2
      have hnn : 0 ≤ ∑ i, |⟪eb i, η⟫| * |⟪eb i, ξ⟫| :=
        Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
      nlinarith [mul_nonneg (norm_nonneg η) (norm_nonneg ξ)]
    calc |∑ i, (A.det / μ i) * ⟪eb i, η⟫ * ⟪eb i, ξ⟫|
        ≤ (Lam₀ ^ (d + 1) / lam₀) * ∑ i, |⟪eb i, η⟫| * |⟪eb i, ξ⟫| := h1
      _ ≤ (Lam₀ ^ (d + 1) / lam₀) * (‖η‖ * ‖ξ‖) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = (Lam₀ ^ (d + 1) / lam₀) * ‖η‖ * ‖ξ‖ := by ring

lemma adjugate_segment_elliptic
    {A₀ A₁ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} {lam₀ Lam₀ : ℝ}
    (hlam₀ : 0 < lam₀) (hLam₀ : lam₀ ≤ Lam₀)
    (hA₀ : A₀.IsHermitian) (hA₁ : A₁.IsHermitian)
    (h0 : ∀ ξ : Ed, lam₀ * ‖ξ‖ ^ 2 ≤ A₀.toQuadraticForm' ξ ∧
      A₀.toQuadraticForm' ξ ≤ Lam₀ * ‖ξ‖ ^ 2)
    (h1 : ∀ ξ : Ed, lam₀ * ‖ξ‖ ^ 2 ≤ A₁.toQuadraticForm' ξ ∧
      A₁.toQuadraticForm' ξ ≤ Lam₀ * ‖ξ‖ ^ 2) :
    let B : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
      Matrix.of fun i j => ∫ t in (0 : ℝ)..1, ((1 - t) • A₀ + t • A₁).adjugate i j
    (∀ ξ : Ed, (lam₀ ^ (d + 1) / Lam₀) * ‖ξ‖ ^ 2 ≤ B.toQuadraticForm' ξ) ∧
    (∀ η ξ : Ed, |η.ofLp ⬝ᵥ (B *ᵥ ξ.ofLp)| ≤ (Lam₀ ^ (d + 1) / lam₀) * ‖η‖ * ‖ξ‖) := by
  intro B
  let M : ℝ → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := fun t => (1 - t) • A₀ + t • A₁
  have hadj_c : ∀ i j, Continuous (fun t : ℝ => (M t).adjugate i j) :=
    fun i j => continuous_adjugate_segment_entry A₀ A₁ i j
  have hM_ell : ∀ t ∈ Icc (0 : ℝ) 1,
      (∀ ξ : Ed, (lam₀ ^ (d + 1) / Lam₀) * ‖ξ‖ ^ 2 ≤ (M t).adjugate.toQuadraticForm' ξ) ∧
      (∀ η ξ : Ed, |η.ofLp ⬝ᵥ ((M t).adjugate *ᵥ ξ.ofLp)| ≤
        (Lam₀ ^ (d + 1) / lam₀) * ‖η‖ * ‖ξ‖) := by
    intro t ht
    have hMt_herm : (M t).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_smul, star_trivial, star_trivial, hA₀, hA₁]
    have hq : ∀ ξ : Ed, (M t).toQuadraticForm' ξ =
        (1 - t) * A₀.toQuadraticForm' ξ + t * A₁.toQuadraticForm' ξ := fun ξ => by
      simp [M, Matrix.toQuadraticForm'_apply, smul_eq_mul]
    exact adjugate_elliptic_of_isHermitian hlam₀ hLam₀ hMt_herm
      (fun ξ => by rw [hq ξ]; nlinarith [ht.1, ht.2, (h0 ξ).1, (h1 ξ).1])
      (fun ξ => by rw [hq ξ]; nlinarith [ht.1, ht.2, (h0 ξ).2, (h1 ξ).2])
  have hdot_int : ∀ η ξ : Ed, η.ofLp ⬝ᵥ (B *ᵥ ξ.ofLp) =
      ∫ t in (0 : ℝ)..1, η.ofLp ⬝ᵥ ((M t).adjugate *ᵥ ξ.ofLp) := fun η ξ => by
    have hL : η.ofLp ⬝ᵥ (B *ᵥ ξ.ofLp) =
        ∑ i, ∑ j, ∫ t in (0 : ℝ)..1, η i * ((M t).adjugate i j * ξ j) := by
      simp only [dotProduct, Matrix.mulVec, B, Matrix.of_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_const_mul]
    rw [hL]
    have hsum1 : ∀ i, ∑ j, ∫ t in (0 : ℝ)..1, η i * ((M t).adjugate i j * ξ j) =
        ∫ t in (0 : ℝ)..1, ∑ j, η i * ((M t).adjugate i j * ξ j) := fun i =>
      (intervalIntegral.integral_finsetSum fun j _ =>
        (continuous_const.mul ((hadj_c i j).mul continuous_const)).intervalIntegrable 0 1).symm
    simp_rw [hsum1]
    have hci : ∀ i : Fin (d + 1), Continuous
        (fun t : ℝ => ∑ j : Fin (d + 1), η i * ((M t).adjugate i j * ξ j)) :=
      fun i => continuous_finsetSum Finset.univ fun j _ =>
        continuous_const.mul ((hadj_c i j).mul continuous_const)
    rw [← intervalIntegral.integral_finsetSum (s := Finset.univ)
      (f := fun i t => ∑ j : Fin (d + 1), η i * ((M t).adjugate i j * ξ j))
      fun i _ => (hci i).intervalIntegrable 0 1]
    exact intervalIntegral.integral_congr fun _ _ => by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine ⟨fun ξ => ?_, fun η ξ => ?_⟩
  · rw [Matrix.toQuadraticForm'_apply, hdot_int ξ ξ,
      show (lam₀ ^ (d + 1) / Lam₀) * ‖ξ‖ ^ 2 =
        ∫ _t in (0 : ℝ)..1, (lam₀ ^ (d + 1) / Lam₀) * ‖ξ‖ ^ 2 by simp]
    have hq_cont : Continuous (fun t : ℝ => ξ.ofLp ⬝ᵥ ((M t).adjugate *ᵥ ξ.ofLp)) := by
      have hc : Continuous (fun t : ℝ =>
          ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), ξ i * ((M t).adjugate i j * ξ j)) :=
        continuous_finsetSum Finset.univ fun i _ =>
          continuous_finsetSum Finset.univ fun j _ =>
            continuous_const.mul ((hadj_c i j).mul continuous_const)
      exact hc.congr fun _ => by simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
      (hq_cont.intervalIntegrable 0 1) fun t ht => by
      simpa only [Matrix.toQuadraticForm'_apply] using (hM_ell t ht).1 ξ
  · rw [hdot_int η ξ, ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := (Lam₀ ^ (d + 1) / lam₀) * ‖η‖ * ‖ξ‖) fun t ht => ?_).trans (by simp)
    rw [uIoc_of_le zero_le_one] at ht
    rw [Real.norm_eq_abs]
    exact (hM_ell t (Ioc_subset_Icc_self ht)).2 η ξ

end LinearAlgebraHelpers

/-! ### Section 2: Smooth Uniformly Convex Inner Approximation of a Normalized Convex Set -/

section SmoothConvexApprox

variable {d : ℕ}

local notation "Ed" => EuclideanSpace ℝ (Fin (d + 1))

/-- A `C²` globally convex function has positive-semidefinite Hessian everywhere. -/
private lemma hessian_nonneg_of_convexOn_univ {f : Ed → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_cd2 : ContDiff ℝ 2 f) (x v : Ed) :
    0 ≤ ⟪fderiv ℝ (∇ f) x v, v⟫ := by
  have hf1 : Differentiable ℝ f := hf_cd2.differentiable two_ne_zero
  have hgrad_diff : Differentiable ℝ (∇ f) :=
    ((toDual ℝ Ed).symm.contDiff.comp (hf_cd2.fderiv_right (m := 1) (by norm_num))).differentiable
      one_ne_zero
  have hline : HasDerivAt (fun t : ℝ => ⟪∇ f (x + t • v), v⟫) ⟪fderiv ℝ (∇ f) x v, v⟫ 0 := by
    have h1 : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have h2 : HasDerivAt (fun t : ℝ => ∇ f (x + t • v)) (fderiv ℝ (∇ f) x v) 0 := by
      have hf' : HasFDerivAt (∇ f) (fderiv ℝ (∇ f) x) (x + (0 : ℝ) • v) := by
        simpa using (hgrad_diff x).hasFDerivAt
      exact hf'.comp_hasDerivAt 0 h1
    simpa using h2.inner ℝ (hasDerivAt_const 0 v)
  have hslope : Tendsto (fun t : ℝ => (⟪∇ f (x + t • v), v⟫ - ⟪∇ f x, v⟫) / t) (𝓝[>] 0)
      (𝓝 ⟪fderiv ℝ (∇ f) x v, v⟫) := by
    simpa [smul_eq_mul, div_eq_inv_mul] using
      (hasDerivAt_iff_tendsto_slope_zero.1 hline).mono_left
        (nhdsWithin_mono (0 : ℝ) (s := Ioi 0) fun _ ht => ne_of_gt ht)
  refine ge_of_tendsto hslope ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have h1 := PaperLib.MongeAmpere.inner_grad_le_sub_of_convex hf_conv (hf1 x) (y := x + t • v)
  have h2 := PaperLib.MongeAmpere.inner_grad_le_sub_of_convex hf_conv (hf1 (x + t • v)) (y := x)
  rw [add_sub_cancel_left, real_inner_smul_right] at h1
  rw [sub_add_cancel_left, inner_neg_right, real_inner_smul_right] at h2
  have hnn : 0 ≤ t * (⟪∇ f (x + t • v), v⟫ - ⟪∇ f x, v⟫) := by linarith
  have hdiff_nn : 0 ≤ ⟪∇ f (x + t • v), v⟫ - ⟪∇ f x, v⟫ := nonneg_of_mul_nonneg_right hnn ht
  exact div_nonneg hdiff_nn ht.le

/-- **Smooth uniformly convex inner approximation**: every open convex set `Ω ⊆ ℝ^{d+1}`
with `ball 0 r₀ ⊆ Ω ⊆ ball 0 1` (`0 < r₀ ≤ 1`) and every `τ ∈ (0, 1/4)` admits a smooth
uniformly convex open set `D` (`IsUniformlyConvexDomainOfClass 5 D`) with
`(1 - τ) • Ω ⊆ D` and `closure D ⊆ Ω`. -/
theorem exists_uniformlyConvex_inner_approx {Ω : Set Ed} {r₀ τ : ℝ}
    (hr₀ : 0 < r₀) (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω)
    (hΩ_in : Metric.ball (0 : Ed) r₀ ⊆ Ω) (hΩ_out : Ω ⊆ Metric.ball (0 : Ed) 1)
    (hτ0 : 0 < τ) (hτ1 : τ < 1 / 4) :
    ∃ D : Set Ed,
      PaperLib.PDE.IsUniformlyConvexDomainOfClass 5 D ∧
      (1 - τ) • Ω ⊆ D ∧
      closure D ⊆ Ω := by
  have hΩ_nhds : Ω ∈ 𝓝 (0 : Ed) := Filter.mem_of_superset (Metric.ball_mem_nhds 0 hr₀) hΩ_in
  have hΩ_abs : Absorbent ℝ Ω := absorbent_nhds_zero hΩ_nhds
  -- Properties of `gauge Ω`.
  have hgauge_lo : ∀ x : Ed, ‖x‖ ≤ gauge Ω x := fun x => by
    have := gauge_mono hΩ_abs hΩ_out x
    rwa [gauge_unit_ball] at this
  have hgauge_hi : ∀ x : Ed, gauge Ω x ≤ ‖x‖ / r₀ := fun x => by
    have := gauge_mono (absorbent_ball_zero hr₀) hΩ_in x
    rwa [gauge_ball hr₀.le] at this
  have hgauge_conv : ConvexOn ℝ Set.univ (gauge Ω) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb _ => ?_⟩
    simp only [smul_eq_mul]
    calc gauge Ω (a • x + b • y) ≤ gauge Ω (a • x) + gauge Ω (b • y) :=
          gauge_add_le hΩ_conv hΩ_abs _ _
      _ = a * gauge Ω x + b * gauge Ω y := by
          rw [gauge_smul_of_nonneg ha, gauge_smul_of_nonneg hb]; simp only [smul_eq_mul]
  have hgauge_cont : Continuous (gauge Ω) := by
    have hlip : LipschitzWith (r₀⁻¹).toNNReal (gauge Ω) := by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (inv_nonneg.2 hr₀.le)]
      have h1 : gauge Ω x - gauge Ω y ≤ ‖x - y‖ / r₀ := by
        have hx := gauge_add_le hΩ_conv hΩ_abs y (x - y)
        rw [add_sub_cancel] at hx
        linarith [hgauge_hi (x - y)]
      have h2 : gauge Ω y - gauge Ω x ≤ ‖x - y‖ / r₀ := by
        have hy := gauge_add_le hΩ_conv hΩ_abs x (y - x)
        rw [add_sub_cancel] at hy
        rw [norm_sub_rev] at *
        linarith [hgauge_hi (y - x)]
      rw [abs_le, inv_mul_eq_div]
      exact ⟨by linarith, by linarith⟩
    exact hlip.continuous
  let g₀ : Ed → ℝ := fun x => (gauge Ω x) ^ 2
  have hg₀_cont : Continuous g₀ := hgauge_cont.pow 2
  have hg₀_conv : ConvexOn ℝ Set.univ g₀ := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    have h1 := hgauge_conv.2 (mem_univ x) (mem_univ y) ha hb hab
    have hsq : (a * gauge Ω x + b * gauge Ω y) ^ 2 ≤ a * (gauge Ω x) ^ 2 + b * (gauge Ω y) ^ 2 := by
      have : a * (gauge Ω x) ^ 2 + b * (gauge Ω y) ^ 2 - (a * gauge Ω x + b * gauge Ω y) ^ 2 =
          a * b * (gauge Ω x - gauge Ω y) ^ 2 := by
        have ha1 : a = 1 - b := by linarith
        rw [ha1]; ring
      nlinarith [mul_nonneg ha hb, sq_nonneg (gauge Ω x - gauge Ω y)]
    have hnn : 0 ≤ gauge Ω (a • x + b • y) := gauge_nonneg _
    have hle2 : (gauge Ω (a • x + b • y)) ^ 2 ≤ (a * gauge Ω x + b * gauge Ω y) ^ 2 :=
      pow_le_pow_left₀ hnn (by simpa [smul_eq_mul] using h1) 2
    simpa [g₀, smul_eq_mul] using hle2.trans hsq
  -- Mollify `g₀` with a shrinking smooth bump function.
  have : HasContDiffBump Ed := ⟨⟨ContDiffBumpBase.ofInnerProductSpace Ed⟩⟩
  let bump : ℕ → ContDiffBump (0 : Ed) := ContDiffBump.shrinking (by norm_num : (0 : ℝ) < 1 / 2)
  have hbump_tend : Tendsto (fun k => (bump k).rOut) atTop (𝓝 0) :=
    ContDiffBump.tendsto_rOut_shrinking (by norm_num : (0 : ℝ) < 1 / 2)
  have hthick_sub : Metric.thickening (1 / 2 : ℝ) (Metric.closedBall (0 : Ed) 3) ⊆
      Metric.closedBall (0 : Ed) 4 := fun y hy => by
    obtain ⟨z, hz, hzy⟩ := Metric.mem_thickening_iff.1 hy
    rw [mem_closedBall_zero_iff] at hz ⊢
    calc ‖y‖ = dist y 0 := (dist_zero_right y).symm
      _ ≤ dist y z + dist z 0 := dist_triangle y z 0
      _ ≤ 1 / 2 + 3 := add_le_add hzy.le (by simpa [dist_zero_right] using hz)
      _ ≤ 4 := by norm_num
  have hunif : UniformContinuousOn g₀
      (Metric.thickening (1 / 2 : ℝ) (Metric.closedBall (0 : Ed) 3)) :=
    ((isCompact_closedBall (0 : Ed) 4).uniformContinuousOn_of_continuous hg₀_cont.continuousOn).mono
      hthick_sub
  have htend := ContDiffBump.tendstoUniformlyOn_normed_convolution (μ := (volume : Measure Ed))
    hbump_tend (by norm_num : (0 : ℝ) < 1 / 2) hunif
  rw [Metric.tendstoUniformlyOn_iff] at htend
  obtain ⟨k, hk⟩ := (htend (τ / 4) (by positivity)).exists
  let φ : Ed → ℝ := (bump k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g₀
  have hφ_cd : ContDiff ℝ ∞ φ :=
    (bump k).hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      (bump k).contDiff_normed hg₀_cont.locallyIntegrable
  have hφ_close : ∀ x ∈ Metric.closedBall (0 : Ed) 3, |φ x - g₀ x| < τ / 4 := fun x hx => by
    have h := hk x hx
    rwa [dist_comm, Real.dist_eq] at h
  -- Convolution of a convex function with a nonnegative bump is convex.
  have hφ_conv : ConvexOn ℝ Set.univ φ := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    have hconv_eq : ∀ z : Ed, φ z = ∫ t : Ed, (bump k).normed volume t * g₀ (z - t) ∂volume := fun z => by
      simp [φ, convolution_def]
    have hint : ∀ z : Ed, Integrable (fun t : Ed => (bump k).normed volume t * g₀ (z - t)) volume :=
      fun z => ((bump k).continuous_normed.mul
        (hg₀_cont.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
        ((bump k).hasCompactSupport_normed.mul_right)
    rw [hconv_eq, hconv_eq, hconv_eq, smul_eq_mul, smul_eq_mul,
      ← integral_const_mul, ← integral_const_mul, ← integral_add ((hint x).const_mul a) ((hint y).const_mul b)]
    refine integral_mono (hint (a • x + b • y)) (((hint x).const_mul a).add ((hint y).const_mul b)) fun t => ?_
    have hsplit : (a • x + b • y) - t = a • (x - t) + b • (y - t) := by
      have : t = a • t + b • t := by rw [← add_smul, hab, one_smul]
      calc (a • x + b • y) - t = (a • x + b • y) - (a • t + b • t) := by rw [← this]
        _ = a • (x - t) + b • (y - t) := by rw [smul_sub, smul_sub]; abel
    have hcv := hg₀_conv.2 (mem_univ (x - t)) (mem_univ (y - t)) ha hb hab
    simp only [smul_eq_mul] at hcv
    rw [hsplit]
    have hnn : 0 ≤ (bump k).normed volume t := (bump k).nonneg_normed t
    nlinarith
  -- Add `ε * ‖x‖²` to obtain a globally uniformly convex `C^∞` defining function `ψ`.
  set ε : ℝ := τ / 40
  have hε_pos : 0 < ε := by positivity
  let ψ : Ed → ℝ := fun x => φ x + ε * ‖x‖ ^ 2 - (1 - τ)
  have hψ_cd : ContDiff ℝ ∞ ψ :=
    (hφ_cd.add (contDiff_const.mul (contDiff_norm_sq ℝ))).sub contDiff_const
  have hψ_hess : ∀ x v : Ed, (2 * ε) * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ ψ) x v, v⟫ := fun x v => by
    have hφ2 : ContDiff ℝ 2 φ := hφ_cd.of_le (by simp)
    have hq_cd : ContDiff ℝ ∞ (fun y : Ed => ε * ‖y‖ ^ 2) := contDiff_const.mul (contDiff_norm_sq ℝ)
    have hgrad_q : ∀ y : Ed, ∇ (fun z : Ed => ε * ‖z‖ ^ 2) y = (2 * ε) • y := fun y => by
      have h1 : HasFDerivAt (fun z : Ed => ε * ‖z‖ ^ 2) (toDual ℝ Ed ((2 * ε) • y)) y := by
        convert ((hasStrictFDerivAt_norm_sq y).hasFDerivAt).const_mul ε using 1
        ext w; simp [toDual_apply_apply]; ring
      rw [h1.hasGradientAt.gradient, LinearIsometryEquiv.symm_apply_apply]
    have hgrad_ψ : ∇ ψ = fun y => ∇ φ y + (2 * ε) • y := funext fun y => by
      have hf1 : DifferentiableAt ℝ φ y := hφ2.differentiable two_ne_zero y
      have hf2 : DifferentiableAt ℝ (fun z : Ed => ε * ‖z‖ ^ 2) y :=
        hq_cd.differentiable (by simp) y
      have hfd : HasFDerivAt ψ (fderiv ℝ φ y + fderiv ℝ (fun z : Ed => ε * ‖z‖ ^ 2) y) y :=
        (hf1.hasFDerivAt.add hf2.hasFDerivAt).sub_const (1 - τ)
      change (toDual ℝ Ed).symm (fderiv ℝ ψ y) = (toDual ℝ Ed).symm (fderiv ℝ φ y) + (2 * ε) • y
      rw [hfd.fderiv, map_add]
      congr 1
      exact hgrad_q y
    have hgrad_φ_diff : DifferentiableAt ℝ (∇ φ) x :=
      ((toDual ℝ Ed).symm.contDiff.comp (hφ2.fderiv_right (m := 1) (by norm_num))).differentiable
        one_ne_zero x
    have hfd_ψ : fderiv ℝ (∇ ψ) x = fderiv ℝ (∇ φ) x + (2 * ε) • ContinuousLinearMap.id ℝ Ed := by
      rw [hgrad_ψ]
      exact (hgrad_φ_diff.hasFDerivAt.add ((hasFDerivAt_id x).const_smul (2 * ε))).fderiv
    have happly : (fderiv ℝ (∇ ψ) x) v = (fderiv ℝ (∇ φ) x) v + (2 * ε) • v := by
      rw [hfd_ψ]; rfl
    rw [happly, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    linarith [hessian_nonneg_of_convexOn_univ hφ_conv hφ2 x v]
  have hψ_conv : ConvexOn ℝ Set.univ ψ := by
    have hq_conv : ConvexOn ℝ Set.univ (fun x : Ed => ε * ‖x‖ ^ 2) := by
      refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
      have h1 : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ :=
        (norm_add_le _ _).trans (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
      have h2 : (a * ‖x‖ + b * ‖y‖) ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
        have : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2 = a * b * (‖x‖ - ‖y‖) ^ 2 := by
          have : a = 1 - b := by linarith
          rw [this]; ring
        nlinarith [mul_nonneg ha hb, sq_nonneg (‖x‖ - ‖y‖)]
      have h3 : ‖a • x + b • y‖ ^ 2 ≤ (a * ‖x‖ + b * ‖y‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
      simp only [smul_eq_mul]; nlinarith
    exact (hφ_conv.add hq_conv).add (convexOn_const (-(1 - τ)) convex_univ)
  -- Define `D = {x | ψ x < 0}` and verify all properties.
  let D : Set Ed := {x : Ed | ψ x < 0}
  have hD_open : IsOpen D := isOpen_lt hψ_cd.continuous continuous_const
  have hD_conv : Convex ℝ D := by
    intro x hx y hy a b ha hb hab
    have h1 := hψ_conv.2 (mem_univ x) (mem_univ y) ha hb hab
    simp only [smul_eq_mul] at h1
    change ψ (a • x + b • y) < 0
    rcases ha.eq_or_lt with rfl | ha'
    · have hb1 : b = 1 := by linarith
      subst hb1; linarith [show ψ y < 0 from hy]
    · nlinarith [show ψ x < 0 from hx, show ψ y < 0 from hy, hb]
  have hD_sub_ball : D ⊆ Metric.ball (0 : Ed) 3 := by
    intro x hx
    rw [mem_ball_zero_iff]
    by_contra hge; push Not at hge
    -- For `‖x‖ ≥ 3` and `‖t‖ ≤ 1/2`, `g₀(x - t) ≥ ‖x - t‖² ≥ (5/2)² > 2`, so `φ x ≥ 2`.
    have hφ_ge : 2 ≤ φ x := by
      have hconv_eq : φ x = ∫ t : Ed, (bump k).normed volume t * g₀ (x - t) ∂volume := by
        simp [φ, convolution_def]
      rw [hconv_eq]
      have hsupp : (bump k).rOut ≤ 1 / 2 := ContDiffBump.rOut_shrinking_le _ k
      have hint1 : Integrable (fun t : Ed => (bump k).normed volume t * 2) volume :=
        ((bump k).continuous_normed.mul continuous_const).integrable_of_hasCompactSupport
          ((bump k).hasCompactSupport_normed.mul_right)
      have hint2 : Integrable (fun t : Ed => (bump k).normed volume t * g₀ (x - t)) volume :=
        ((bump k).continuous_normed.mul (hg₀_cont.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
          ((bump k).hasCompactSupport_normed.mul_right)
      have hle : ∫ t : Ed, (bump k).normed volume t * 2 ∂volume ≤
          ∫ t : Ed, (bump k).normed volume t * g₀ (x - t) ∂volume := by
        refine integral_mono hint1 hint2 fun t => ?_
        by_cases ht : t ∈ Metric.ball (0 : Ed) (bump k).rOut
        · rw [mem_ball_zero_iff] at ht
          have hxt : (5 / 2 : ℝ) ≤ ‖x - t‖ := by
            have := norm_sub_norm_le x t; linarith
          have hg2 : 2 ≤ g₀ (x - t) := by
            have h1 : ‖x - t‖ ≤ gauge Ω (x - t) := hgauge_lo (x - t)
            dsimp only [g₀]; nlinarith
          exact mul_le_mul_of_nonneg_left hg2 ((bump k).nonneg_normed t)
        · have h0 : (bump k).normed volume t = 0 := by
            have hnot : t ∉ Function.support ((bump k).normed volume) := by
              rw [(bump k).support_normed_eq]; exact ht
            exact Function.notMem_support.mp hnot
          simp [h0]
      have hconst : ∫ t : Ed, (bump k).normed volume t * 2 ∂volume = 2 := by
        rw [integral_mul_const, (bump k).integral_normed, one_mul]
      linarith
    have hψ_pos : 0 < ψ x := by
      dsimp only [ψ]; nlinarith [sq_nonneg ‖x‖]
    exact not_lt_of_gt hψ_pos hx
  have hD_bdd : Bornology.IsBounded D := isBounded_ball.subset hD_sub_ball
  have hsub_in : (1 - τ) • Ω ⊆ D := by
    rintro _ ⟨y, hy, rfl⟩
    have hy_norm : ‖y‖ < 1 := mem_ball_zero_iff.mp (hΩ_out hy)
    have hmem3 : (1 - τ) • y ∈ Metric.closedBall (0 : Ed) 3 := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by linarith)]; nlinarith
    have hgy : gauge Ω y < 1 := (gauge_lt_one_iff_mem_interior hΩ_conv hΩ_nhds).mpr
      (hΩ_open.interior_eq.symm ▸ hy)
    have hg0_lt : g₀ ((1 - τ) • y) < (1 - τ) ^ 2 := by
      dsimp only [g₀]
      rw [gauge_smul_of_nonneg (by linarith : 0 ≤ 1 - τ), smul_eq_mul]
      have h1τ : 0 < 1 - τ := by linarith
      have hlt : (1 - τ) * gauge Ω y < 1 - τ := by nlinarith [gauge_nonneg (s := Ω) y]
      have hnn : 0 ≤ (1 - τ) * gauge Ω y := mul_nonneg h1τ.le (gauge_nonneg (s := Ω) y)
      nlinarith
    have hcl := (abs_lt.mp (hφ_close _ hmem3)).2
    have hnorm_le : ‖(1 - τ) • y‖ ^ 2 ≤ 1 := by
      have h1 : ‖(1 - τ) • y‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg (by linarith)]; nlinarith [norm_nonneg y]
      calc ‖(1 - τ) • y‖ ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = 1 := one_pow 2
    change ψ ((1 - τ) • y) < 0
    dsimp only [ψ, ε] at hcl ⊢
    nlinarith
  have h0D : (0 : Ed) ∈ D := hsub_in ⟨0, hΩ_in (mem_ball_self hr₀), smul_zero _⟩
  have hclD_sub : closure D ⊆ Ω := by
    intro x hx
    have hx3 : x ∈ Metric.closedBall (0 : Ed) 3 :=
      isClosed_closedBall.closure_subset_iff.mpr (hD_sub_ball.trans ball_subset_closedBall) hx
    have hψ_le : ψ x ≤ 0 := by
      have hcl : IsClosed {y : Ed | ψ y ≤ 0} := isClosed_le hψ_cd.continuous continuous_const
      exact hcl.closure_subset_iff.mpr (fun y (hy : y ∈ D) => show ψ y ≤ 0 from le_of_lt hy) hx
    have hcl := (abs_lt.mp (hφ_close x hx3)).1
    have hnorm_le : ‖x‖ ^ 2 ≤ 9 := by
      have := mem_closedBall_zero_iff.mp hx3; nlinarith [norm_nonneg x]
    have hg0_lt1 : g₀ x < 1 := by
      dsimp only [ψ, ε] at hψ_le ⊢; nlinarith [sq_nonneg ‖x‖]
    have hg_lt1 : gauge Ω x < 1 := by
      dsimp only [g₀] at hg0_lt1
      nlinarith [gauge_nonneg (s := Ω) x]
    exact hΩ_open.interior_eq ▸ (gauge_lt_one_iff_mem_interior hΩ_conv hΩ_nhds).mp hg_lt1
  have hfr_ψ : ∀ x ∈ frontier D, ψ x = 0 ∧ ∇ ψ x ≠ 0 := fun x hx => by
    have hle : ψ x ≤ 0 := by
      have hcl : IsClosed {y : Ed | ψ y ≤ 0} := isClosed_le hψ_cd.continuous continuous_const
      exact hcl.closure_subset_iff.mpr (fun y (hy : y ∈ D) => show ψ y ≤ 0 from le_of_lt hy) hx.1
    have hge : 0 ≤ ψ x := by
      by_contra hlt; push Not at hlt
      exact hx.2 (hD_open.interior_eq.symm ▸ hlt)
    have h0 : ψ x = 0 := le_antisymm hle hge
    refine ⟨h0, fun hgrad0 => ?_⟩
    have hsupp := PaperLib.MongeAmpere.inner_grad_le_sub_of_convex hψ_conv
      (hψ_cd.differentiable (by simp) x) (y := 0)
    rw [hgrad0, inner_zero_left, h0, sub_zero] at hsupp
    exact not_lt_of_ge hsupp h0D
  refine ⟨D, ?_, hsub_in, hclD_sub⟩
  rw [PaperLib.PDE.isUniformlyConvexDomainOfClass_iff]
  refine ⟨Nat.succ_pos d, hD_open, hD_bdd, ⟨0, h0D⟩, hD_conv,
    Set.univ, ψ, 2 * ε, isOpen_univ, subset_univ _,
    (hψ_cd.of_le (by simp)).contDiffOn, (hψ_cd.of_le (by simp)).contDiffOn, by positivity,
    fun x _ => Iff.rfl, hfr_ψ, fun x _ v => hψ_hess x v⟩

end SmoothConvexApprox

/-! ### Section 3: Linearized Schauder Decay on Unit Balls -/

section LinearizedSchauder

variable {d : ℕ}

local notation "Ed" => EuclideanSpace ℝ (Fin (d + 1))

/-- Uniform `C²` Hessian bounds and `C³` bounds on `ball 0 ρ₀` for smooth convex solutions of
`det (D² h) = 1` on `ball 0 1` uniformly close to `(1/2) ‖z‖²`. -/
private lemma exists_const_det_ball_hess_and_c3_bounds (d : ℕ) :
    ∃ (ρ₀ δ_pog lam₂ Lam₂ C₃ : ℝ),
      0 < ρ₀ ∧ ρ₀ ≤ 1 / 4 ∧ 0 < δ_pog ∧ 0 < lam₂ ∧ lam₂ ≤ 1 ∧ 1 ≤ Lam₂ ∧ 0 ≤ C₃ ∧
      ∀ {h : EuclideanSpace ℝ (Fin (d + 1)) → ℝ},
        ContDiffOn ℝ ∞ h (Metric.ball 0 1) →
        ConvexOn ℝ (Metric.ball 0 1) h →
        (∀ z ∈ Metric.ball 0 1, ∀ v : EuclideanSpace ℝ (Fin (d + 1)), v ≠ 0 →
          0 < ⟪fderiv ℝ (∇ h) z v, v⟫) →
        (∀ z ∈ Metric.ball 0 1, (fderiv ℝ (∇ h) z).det = 1) →
        (∀ z ∈ Metric.ball 0 1, |h z - (1 / 2 : ℝ) * ‖z‖ ^ 2| ≤ δ_pog) →
        (∀ z ∈ Metric.ball 0 ρ₀, ∀ ξ : EuclideanSpace ℝ (Fin (d + 1)),
          lam₂ * ‖ξ‖ ^ 2 ≤ ⟪fderiv ℝ (∇ h) z ξ, ξ⟫ ∧
          ⟪fderiv ℝ (∇ h) z ξ, ξ⟫ ≤ Lam₂ * ‖ξ‖ ^ 2) ∧
        (∀ z ∈ Metric.ball 0 ρ₀, ‖iteratedFDeriv ℝ 3 h z‖ ≤ C₃) := by
  obtain ⟨ρ₀_c3, δ₀_c3, C₃, hρ₀_c3_pos, hρ₀_c3_le, hδ₀_c3_pos, hC₃_nn, hC3_bound⟩ :=
    PaperLib.MongeAmpere.exists_const_det_ball_c2_c3_bounds (n := d + 1) (Nat.succ_pos d)
      (c₀ := 1 / 4) (L := 2) (c_lo := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  let δ_pog : ℝ := min δ₀_c3 (1 / 32)
  let ρ₀ : ℝ := min ρ₀_c3 (1 / 4)
  let M₀ : ℝ := 1 + 1 / 32
  let M₁ : ℝ := 32 * M₀
  let Λ₂_raw : ℝ := 16 * Real.exp ((1 / 2 : ℝ) * M₁ ^ 2) * (((d + 1 : ℕ) : ℝ) + 3 * M₁ ^ 2)
  let Lam₂ : ℝ := max 1 Λ₂_raw
  let lam₂ : ℝ := min 1 (1 / Lam₂ ^ d)
  have hρ₀_pos : 0 < ρ₀ := lt_min hρ₀_c3_pos (by norm_num)
  have hδ_pog_pos : 0 < δ_pog := lt_min hδ₀_c3_pos (by norm_num)
  have hΛ₂_pos : 0 < Λ₂_raw := by dsimp only [Λ₂_raw, M₁, M₀]; positivity
  have hLam₂_ge : 1 ≤ Lam₂ := le_max_left 1 Λ₂_raw
  have hLam₂_pos : 0 < Lam₂ := lt_of_lt_of_le zero_lt_one hLam₂_ge
  have hlam₂_pos : 0 < lam₂ := lt_min zero_lt_one (by positivity)
  refine ⟨ρ₀, δ_pog, lam₂, Lam₂, C₃, hρ₀_pos, min_le_right _ _, hδ_pog_pos, hlam₂_pos,
    min_le_left _ _, hLam₂_ge, hC₃_nn, ?_⟩
  intro h hh_cd hh_conv hh_pd hh_det hh_close
  have hu₀_quad : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
      (1 / 4 : ℝ) * ‖z‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖z‖ ^ 2 ∧
      (1 / 2 : ℝ) * ‖z‖ ^ 2 ≤ (2 / 2 : ℝ) * ‖z‖ ^ 2 := fun z _ => by
    constructor <;> nlinarith [sq_nonneg ‖z‖]
  have hc3 : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) ρ₀,
      ‖iteratedFDeriv ℝ 3 h z‖ ≤ C₃ := fun z hz =>
    hC3_bound (by norm_num : (1 / 2 : ℝ) ≤ 1) hh_cd hh_conv hh_pd hh_det hu₀_quad
      (fun y hy => (hh_close y hy).trans (min_le_left _ _)) z
      (Metric.ball_subset_ball (min_le_left _ _) hz)
  refine ⟨fun z hz ξ => ?_, hc3⟩
  -- Pogorelov interior `C²` bound on `S = {y ∈ ball 0 1 | h y < 1 / 8}`.
  let S : Set (EuclideanSpace ℝ (Fin (d + 1))) := {y ∈ Metric.ball 0 1 | h y < 1 / 8}
  have hS_open : IsOpen S := hh_cd.continuousOn.isOpen_inter_preimage isOpen_ball isOpen_Iio
  have hS_sub_78 : S ⊆ Metric.ball 0 (7 / 8 : ℝ) := fun y hy => by
    rw [mem_ball_zero_iff]; by_contra hge; push Not at hge
    have hcl := (abs_le.mp ((hh_close y hy.1).trans (min_le_right _ _))).1
    have hsq : (7 / 8 : ℝ) ^ 2 ≤ ‖y‖ ^ 2 := by nlinarith
    linarith [hy.2]
  have hS_cl : closure S ⊆ Metric.ball 0 1 :=
    (closure_mono hS_sub_78).trans (closure_ball_subset_closedBall.trans
      (closedBall_subset_ball (by norm_num)))
  have hS_fr : ∀ y ∈ frontier S, h y = 1 / 8 := fun y hy => by
    have hyB : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 := hS_cl hy.1
    have hle : h y ≤ 1 / 8 := by
      obtain ⟨seq, hseq_mem, hseq_lim⟩ := mem_closure_iff_seq_limit.mp hy.1
      have hcont := hh_cd.continuousOn.continuousAt (isOpen_ball.mem_nhds hyB)
      exact le_of_tendsto (hcont.tendsto.comp hseq_lim)
        (Eventually.of_forall fun k => (hseq_mem k).2.le)
    have hge : 1 / 8 ≤ h y := by
      by_contra hlt; push Not at hlt
      exact hy.2 (hS_open.interior_eq.symm ▸ ⟨hyB, hlt⟩)
    linarith
  have hh_abs : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, |h y| ≤ M₀ := fun y hy => by
    have hyn : ‖y‖ < 1 := mem_ball_zero_iff.mp hy
    have hsq : ‖y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg y]
    have hcl := abs_le.mp ((hh_close y hy).trans (min_le_right _ _))
    rw [abs_le]; dsimp only [M₀]; constructor <;> nlinarith [sq_nonneg ‖y‖]
  have hgrad_bd : ∀ y ∈ S, ‖∇ h y‖ ≤ M₁ := fun y hy => by
    -- Convexity gradient bound on `ball 0 (7/8) ⊂ ball 0 1`.
    have hy78 : ‖y‖ < 7 / 8 := mem_ball_zero_iff.mp (hS_sub_78 hy)
    by_cases hg0 : ∇ h y = 0
    · rw [hg0, norm_zero]; dsimp only [M₁, M₀]; positivity
    · have hgn : 0 < ‖∇ h y‖ := norm_pos_iff.mpr hg0
      set w : EuclideanSpace ℝ (Fin (d + 1)) := y + ((1 / 16 : ℝ) / ‖∇ h y‖) • ∇ h y
      have hwB : w ∈ Metric.ball 0 1 := by
        rw [mem_ball_zero_iff]
        calc ‖w‖ ≤ ‖y‖ + ‖((1 / 16 : ℝ) / ‖∇ h y‖) • ∇ h y‖ := norm_add_le _ _
          _ = ‖y‖ + 1 / 16 := by
              rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hgn.ne']
          _ < 1 := by linarith
      have hseg : ∀ t ∈ Icc (0 : ℝ) 1, y + t • (w - y) ∈ Metric.ball 0 1 := fun t ht => by
        rw [show y + t • (w - y) = (1 - t) • y + t • w by module]
        exact (convex_ball 0 1) hy.1 hwB (sub_nonneg.mpr ht.2) ht.1 (by ring)
      have hline_conv : ConvexOn ℝ (Icc (0 : ℝ) 1) (fun t : ℝ => h (y + t • (w - y))) := by
        refine ⟨convex_Icc 0 1, fun s hs t ht a b ha hb hab => ?_⟩
        have heq : y + (a * s + b * t) • (w - y) =
            a • (y + s • (w - y)) + b • (y + t • (w - y)) := by
          calc y + (a * s + b * t) • (w - y)
              = (a + b) • y + (a * s + b * t) • (w - y) := by rw [hab, one_smul]
            _ = a • (y + s • (w - y)) + b • (y + t • (w - y)) := by module
        simpa [smul_eq_mul, heq] using hh_conv.2 (hseg s hs) (hseg t ht) ha hb hab
      have hderiv0 : HasDerivAt (fun t : ℝ => h (y + t • (w - y))) ⟪∇ h y, w - y⟫ 0 := by
        have h1 : HasDerivAt (fun t : ℝ => y + t • (w - y)) (w - y) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (w - y)).const_add y
        have hh' : HasFDerivAt h (toDual ℝ _ (∇ h y)) (y + (0 : ℝ) • (w - y)) := by
          simpa using ((hh_cd.contDiffAt (isOpen_ball.mem_nhds hy.1)).differentiableAt
            (by simp)).hasGradientAt.hasFDerivAt
        have hval : (toDual ℝ (EuclideanSpace ℝ (Fin (d + 1))) (∇ h y)) (w - y) = ⟪∇ h y, w - y⟫ := by
          simp
        rw [← hval]
        exact hh'.comp_hasDerivAt 0 h1
      have hslope : Tendsto (fun t : ℝ => (h (y + t • (w - y)) - h y) / t) (𝓝[>] 0)
          (𝓝 ⟪∇ h y, w - y⟫) := by
        simpa [smul_eq_mul, div_eq_inv_mul] using
          (hasDerivAt_iff_tendsto_slope_zero.1 hderiv0).mono_left
            (nhdsWithin_mono (0 : ℝ) (s := Ioi 0) fun _ ht => ne_of_gt ht)
      have hle_sec : ⟪∇ h y, w - y⟫ ≤ h w - h y := by
        refine le_of_tendsto hslope ?_
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
        have h1 := hline_conv.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
          (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)
        simp only [smul_eq_mul, mul_zero, zero_add, mul_one, zero_smul, add_zero, one_smul,
          add_sub_cancel] at h1
        rw [div_le_iff₀ ht.1]; linarith
      have hwy : ⟪∇ h y, w - y⟫ = (1 / 16 : ℝ) * ‖∇ h y‖ := by
        dsimp only [w]
        rw [add_sub_cancel_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp [hgn.ne']
      have hhw := (abs_le.mp (hh_abs w hwB)).2
      have hhy := (abs_le.mp (hh_abs y hy.1)).1
      dsimp only [M₁]; linarith
  let v : EuclideanSpace ℝ (Fin (d + 1)) → ℝ := fun y => h y - 1 / 8
  have hgrad_v : ∇ v = ∇ h := by
    ext y
    have hfv : fderiv ℝ v y = fderiv ℝ h y := by
      change fderiv ℝ (fun x => h x + -(1 / 8 : ℝ)) y = fderiv ℝ h y; exact fderiv_add_const _
    simp [gradient, hfv]
  have hpog := PaperLib.MongeAmpere.pogorelov_hessian_bound_of_const_det (Nat.succ_pos d)
    isOpen_ball hS_open (isBounded_ball.subset hS_sub_78) hS_cl
    (v := v) (c := 1) (M₁ := M₁) (hh_cd.sub contDiffOn_const) one_pos
    (by dsimp only [M₁, M₀]; positivity)
    (fun y hy => by simp only [v]; linarith [hy.2])
    (fun y hy => by simp only [v]; linarith [hS_fr y hy])
    (fun y hy ζ hζ => by rw [hgrad_v]; exact hh_pd y hy.1 ζ hζ)
    (fun y hy => by rw [hgrad_v]; exact hh_det y hy.1)
    (fun y hy => by rw [hgrad_v]; exact hgrad_bd y hy)
  have hzB : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 :=
    Metric.ball_subset_ball ((min_le_right _ _).trans (by norm_num)) hz
  have hz_h : h z ≤ 1 / 16 := by
    have hzn : ‖z‖ < 1 / 4 := mem_ball_zero_iff.mp (Metric.ball_subset_ball (min_le_right _ _) hz)
    have hsq : ‖z‖ ^ 2 ≤ 1 / 16 := by nlinarith [norm_nonneg z]
    have hcl := (abs_le.mp ((hh_close z hzB).trans (min_le_right _ _))).2
    linarith
  have hzS : z ∈ S := ⟨hzB, by linarith⟩
  have hup_Lam₂ : ∀ ζ : EuclideanSpace ℝ (Fin (d + 1)), ⟪fderiv ℝ (∇ h) z ζ, ζ⟫ ≤ Lam₂ * ‖ζ‖ ^ 2 := by
    intro ζ
    have hp := hpog z hzS ζ; rw [hgrad_v] at hp
    have hgap : (1 / 16 : ℝ) ≤ -v z := by simp only [v]; linarith
    have hpos : 0 ≤ ⟪fderiv ℝ (∇ h) z ζ, ζ⟫ := by
      by_cases hζ : ζ = 0
      · subst hζ; simp
      · exact (hh_pd z hzB ζ hζ).le
    have h1 : (1 / 16 : ℝ) * ⟪fderiv ℝ (∇ h) z ζ, ζ⟫ ≤
        Real.exp ((1 / 2 : ℝ) * M₁ ^ 2) * (((d + 1 : ℕ) : ℝ) + 3 * M₁ ^ 2) * ‖ζ‖ ^ 2 :=
      (mul_le_mul_of_nonneg_right hgap hpos).trans hp
    have h2 : ⟪fderiv ℝ (∇ h) z ζ, ζ⟫ ≤ Λ₂_raw * ‖ζ‖ ^ 2 := by dsimp only [Λ₂_raw]; linarith
    exact h2.trans (mul_le_mul_of_nonneg_right (le_max_right 1 Λ₂_raw) (sq_nonneg _))
  have hsymm_z : (fderiv ℝ (∇ h) z).toLinearMap.IsSymmetric := by
    have hcd2 : ContDiffAt ℝ 2 h z :=
      (hh_cd.of_le (by simp)).contDiffAt (isOpen_ball.mem_nhds hzB)
    have hgrad1 : ContDiffAt ℝ 1 (∇ h) z :=
      (toDual ℝ (EuclideanSpace ℝ (Fin (d + 1)))).symm.contDiff.contDiffAt.comp z
        (hcd2.fderiv_right (m := 1) (by norm_num))
    exact TauCeti.isSymmetric_of_hasFDerivAt_gradient
      ((hcd2.eventually (by norm_num)).mono fun y hy => hy.differentiableAt (by norm_num))
      (hgrad1.differentiableAt one_ne_zero).hasFDerivAt
  have hlo_raw := TauCeti.hessian_lower_bound_of_upper_and_det (Nat.succ_pos d)
    hsymm_z (fun ζ hζ => hh_pd z hzB ζ hζ) hLam₂_pos hup_Lam₂ one_pos (hh_det z hzB).ge ξ
  exact ⟨(mul_le_mul_of_nonneg_right (min_le_right 1 _) (sq_nonneg _)).trans hlo_raw, hup_Lam₂ ξ⟩

set_option maxHeartbeats 600000 in
/-- **Linearized Schauder Taylor estimate on `ball 0 1`**: for smooth convex solutions of
`det (D² h) = 1` on `ball 0 1` within `M_e ≤ δ_pog` of `q(z) = (1/2) ‖z‖²`, the difference
`e = h - q` solves a uniformly elliptic linear PDE with `1/2`-Hölder coefficients, giving
`‖D² h(0) - I‖ ≤ C_hess * M_e` and second-order Taylor remainder `≤ C_sch * M_e * ‖y‖^(5/2)` on
`closedBall 0 (ρ₀ / 2)`. -/
private lemma exists_const_det_ball_schauder_taylor (d : ℕ) :
    ∃ (ρ₀ δ_pog Lam₂ C_hess C_sch : ℝ),
      0 < ρ₀ ∧ ρ₀ ≤ 1 / 4 ∧ 0 < δ_pog ∧ 1 ≤ Lam₂ ∧ 0 ≤ C_hess ∧ 0 ≤ C_sch ∧
      ∀ {h : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} {M_e : ℝ},
        0 ≤ M_e → M_e ≤ δ_pog →
        ContDiffOn ℝ ∞ h (Metric.ball 0 1) →
        ConvexOn ℝ (Metric.ball 0 1) h →
        (∀ z ∈ Metric.ball 0 1, ∀ v : EuclideanSpace ℝ (Fin (d + 1)), v ≠ 0 →
          0 < ⟪fderiv ℝ (∇ h) z v, v⟫) →
        (∀ z ∈ Metric.ball 0 1, (fderiv ℝ (∇ h) z).det = 1) →
        (∀ z ∈ Metric.ball 0 1, |h z - (1 / 2 : ℝ) * ‖z‖ ^ 2| ≤ M_e) →
        (∀ z ∈ Metric.ball 0 ρ₀, ∀ ξ : EuclideanSpace ℝ (Fin (d + 1)),
          ⟪fderiv ℝ (∇ h) z ξ, ξ⟫ ≤ Lam₂ * ‖ξ‖ ^ 2) ∧
        ‖fderiv ℝ (∇ h) 0 - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (d + 1)))‖ ≤
          C_hess * M_e ∧
        ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) (ρ₀ / 2),
          |h y - (h 0 + ⟪∇ h 0, y⟫ + (1 / 2 : ℝ) * ⟪fderiv ℝ (∇ h) 0 y, y⟫)| ≤
            C_sch * M_e * ‖y‖ ^ (5 / 2 : ℝ) := by
  obtain ⟨ρ₀, δ_pog, lam₂, Lam₂, C₃, hρ₀_pos, hρ₀_le, hδ_pog_pos, hlam₂_pos, hlam₂_le1,
    hLam₂_ge1, hC₃_nn, hbounds⟩ := exists_const_det_ball_hess_and_c3_bounds d
  -- Universal ellipticity and Hölder bounds for the segment-averaged adjugate matrix `a(x)`.
  set lam_a : ℝ := lam₂ ^ (d + 1) / Lam₂
  set Lam_a : ℝ := Lam₂ ^ (d + 1) / lam₂
  set B_mat : ℝ := ((d : ℝ) + 1) * Lam₂
  choose Ladj hLadj using fun i j => exists_lipschitzOnWith_adjugate_entry (d := d) B_mat i j
  set Ka : ℝ≥0 := (∑ i, ∑ j, Ladj i j) * (((d + 1 : ℕ) : ℝ≥0) * C₃.toNNReal * (2 * ρ₀).toNNReal ^ (1 / 2 : ℝ))
  set r_sch : ℝ := ρ₀ / 2
  have hr_sch_pos : 0 < r_sch := half_pos hρ₀_pos
  set M_sch : ℝ≥0 := (Ka * r_sch ^ (1 / 2 : ℝ)).toNNReal
  obtain ⟨C_sc, hC_sc_nn, hSchauder⟩ :=
    TauCeti.PDE.exists_holderOnWith_iteratedFDeriv_two_closedBall_of_sum_smul_fderiv_fderiv_add_fderiv_add_mul
      (n := d) (α := (1 / 2 : ℝ≥0)) (by norm_num) (by norm_num) lam_a Lam_a M_sch
  set C_sch : ℝ := C_sc * r_sch ^ (-(5 / 2 : ℝ))
  set C_hess : ℝ := 2 / (r_sch / 2) ^ 2 + 3 * C_sch * (r_sch / 2) ^ (1 / 2 : ℝ)
  have hC_sch_nn : 0 ≤ C_sch := by dsimp only [C_sch]; positivity
  have hC_hess_nn : 0 ≤ C_hess := by dsimp only [C_hess]; positivity
  refine ⟨ρ₀, δ_pog, Lam₂, C_hess, C_sch, hρ₀_pos, hρ₀_le, hδ_pog_pos, hLam₂_ge1, hC_hess_nn,
    hC_sch_nn, ?_⟩
  intro h M_e hMe_nn hMe_le hh_cd hh_conv hh_pd hh_det hh_close
  obtain ⟨hHess, hC3⟩ := hbounds hh_cd hh_conv hh_pd hh_det fun z hz => (hh_close z hz).trans hMe_le
  -- Define `q(z) = (1/2) ‖z‖²` and `e(z) = h(z) - q(z)`.
  let q : EuclideanSpace ℝ (Fin (d + 1)) → ℝ := fun z => (1 / 2 : ℝ) * ‖z‖ ^ 2
  let e : EuclideanSpace ℝ (Fin (d + 1)) → ℝ := fun z => h z - q z
  have hq_cd : ContDiff ℝ ∞ q := contDiff_const.mul (contDiff_norm_sq ℝ)
  have hq_grad : ∀ z, ∇ q z = z := fun z => by
    have h1 : HasFDerivAt q (toDual ℝ _ z) z := by
      convert ((hasStrictFDerivAt_norm_sq z).hasFDerivAt).const_mul (1 / 2 : ℝ) using 1
      ext v; simp [toDual_apply_apply]
    rw [h1.hasGradientAt.gradient, LinearIsometryEquiv.symm_apply_apply]
  have hq_hess : ∀ z, fderiv ℝ (∇ q) z = ContinuousLinearMap.id ℝ _ := fun z => by
    rw [show ∇ q = id from funext hq_grad]; exact (hasFDerivAt_id z).fderiv
  have hh_cd2 : ContDiffOn ℝ 2 h (Metric.ball 0 1) := hh_cd.of_le (by simp)
  have he_cd2 : ContDiffOn ℝ 2 e (Metric.ball 0 (2 * r_sch)) := by
    have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) (2 * r_sch) ⊆ Metric.ball 0 1 :=
      Metric.ball_subset_ball (by dsimp only [r_sch]; linarith)
    exact (hh_cd2.mono hsub).sub (hq_cd.of_le (by simp)).contDiffOn
  have he_abs : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) (2 * r_sch),
      |e z| ≤ M_e.toNNReal := fun z hz => by
    have hz1 : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 :=
      Metric.ball_subset_ball (by dsimp only [r_sch]; linarith) hz
    exact (hh_close z hz1).trans (Real.le_coe_toNNReal M_e)
  -- Build the Hessian matrix `H(z)` of `h` and the segment-averaged adjugate matrix `a(z)`.
  let Hmat : EuclideanSpace ℝ (Fin (d + 1)) → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
    fun z => Matrix.of fun i j =>
      fderiv ℝ (fderiv ℝ h) z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  have hH_symm : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, (Hmat z).IsHermitian :=
    fun z hz => by
      ext i j
      simp only [Hmat, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
      exact (hh_cd2.contDiffAt (isOpen_ball.mem_nhds hz)).isSymmSndFDerivAt (by norm_num) _ _
  have hH_quad : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
      ∀ ξ : EuclideanSpace ℝ (Fin (d + 1)),
        (Hmat z).toQuadraticForm' ξ = ⟪fderiv ℝ (∇ h) z ξ, ξ⟫ := fun z hz ξ => by
    rw [Matrix.toQuadraticForm'_apply, TauCeti.fderiv_gradient, TauCeti.inner_hessianOperator_left]
    conv_rhs => rw [TauCeti.eq_sum_smul_single ξ]
    rw [map_sum, map_sum]
    simp only [map_smul, dotProduct, Matrix.mulVec, Hmat, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hclm_sum : (∑ x : Fin (d + 1), ξ.ofLp x • (fderiv ℝ (fderiv ℝ h) z) (EuclideanSpace.single x 1))
        (EuclideanSpace.single i 1) =
        ∑ x : Fin (d + 1), ξ.ofLp x * ((fderiv ℝ (fderiv ℝ h) z) (EuclideanSpace.single x 1))
          (EuclideanSpace.single i 1) := by
      simp [smul_eq_mul]
    rw [hclm_sum, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(hh_cd2.contDiffAt (isOpen_ball.mem_nhds hz)).isSymmSndFDerivAt (by norm_num) _ _]; ring
  have hH_det : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, (Hmat z).det = 1 :=
    fun z hz => by
      rw [← hh_det z hz, TauCeti.fderiv_gradient,
        (EuclideanSpace.basisFun (Fin (d + 1)) ℝ).det_hessianOperator h z]
      congr 1; ext i j
      simp only [Hmat, Matrix.of_apply, EuclideanSpace.basisFun_apply]
      exact ((hh_cd2.contDiffAt (isOpen_ball.mem_nhds hz)).isSymmSndFDerivAt (by norm_num) _ _).symm
  have hH_entry_le : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) ρ₀,
      ∀ i j, |Hmat z i j| ≤ Lam₂ := fun z hz i j => by
    have hz1 : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 :=
      Metric.ball_subset_ball (hρ₀_le.trans (by norm_num)) hz
    have hsymm : ∀ v w, ⟪fderiv ℝ (∇ h) z v, w⟫ = ⟪v, fderiv ℝ (∇ h) z w⟫ := by
      have hcd2 : ContDiffAt ℝ 2 h z := hh_cd2.contDiffAt (isOpen_ball.mem_nhds hz1)
      have hgrad1 : ContDiffAt ℝ 1 (∇ h) z :=
        (toDual ℝ _).symm.contDiff.contDiffAt.comp z (hcd2.fderiv_right (m := 1) (by norm_num))
      exact TauCeti.isSymmetric_of_hasFDerivAt_gradient
        ((hcd2.eventually (by norm_num)).mono fun y hy => hy.differentiableAt (by norm_num))
        (hgrad1.differentiableAt one_ne_zero).hasFDerivAt
    -- Polarization for symmetric PSD operator with quadratic form ≤ Lam₂ ‖v‖².
    let ei : EuclideanSpace ℝ (Fin (d + 1)) := EuclideanSpace.single i 1
    let ej : EuclideanSpace ℝ (Fin (d + 1)) := EuclideanSpace.single j 1
    have hij_eq : Hmat z i j = ⟪fderiv ℝ (∇ h) z ei, ej⟫ := by
      simp only [Hmat, Matrix.of_apply, TauCeti.fderiv_gradient, TauCeti.inner_hessianOperator_left,
        ei, ej]
    rw [hij_eq]
    have hadd := (hHess z hz (ei + ej)).2
    have hsub := (hHess z hz (ei - ej)).2
    have hadd_nn : 0 ≤ ⟪fderiv ℝ (∇ h) z (ei + ej), ei + ej⟫ :=
      (mul_nonneg hlam₂_pos.le (sq_nonneg _)).trans (hHess z hz (ei + ej)).1
    have hsub_nn : 0 ≤ ⟪fderiv ℝ (∇ h) z (ei - ej), ei - ej⟫ :=
      (mul_nonneg hlam₂_pos.le (sq_nonneg _)).trans (hHess z hz (ei - ej)).1
    have hpol : 4 * ⟪fderiv ℝ (∇ h) z ei, ej⟫ =
        ⟪fderiv ℝ (∇ h) z (ei + ej), ei + ej⟫ - ⟪fderiv ℝ (∇ h) z (ei - ej), ei - ej⟫ := by
      simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
      have hcomm : ⟪fderiv ℝ (∇ h) z ej, ei⟫ = ⟪fderiv ℝ (∇ h) z ei, ej⟫ := by
        rw [hsymm ej ei, real_inner_comm]
      linarith
    have hpar : ‖ei + ej‖ ^ 2 + ‖ei - ej‖ ^ 2 = 2 * ‖ei‖ ^ 2 + 2 * ‖ej‖ ^ 2 := by
      rw [norm_add_sq_real, norm_sub_sq_real]; ring
    have hei : ‖ei‖ = 1 := by simp [ei]
    have hej : ‖ej‖ = 1 := by simp [ej]
    have hsq1 : ‖ei + ej‖ ^ 2 ≤ 4 := by nlinarith [sq_nonneg ‖ei - ej‖]
    have hsq2 : ‖ei - ej‖ ^ 2 ≤ 4 := by nlinarith [sq_nonneg ‖ei + ej‖]
    have hup1 : ⟪fderiv ℝ (∇ h) z (ei + ej), ei + ej⟫ ≤ 4 * Lam₂ := by nlinarith
    have hup2 : ⟪fderiv ℝ (∇ h) z (ei - ej), ei - ej⟫ ≤ 4 * Lam₂ := by nlinarith
    rw [abs_le]; constructor <;> linarith
  have hH_norm : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) ρ₀, ‖Hmat z‖ ≤ B_mat :=
    fun z hz => linfty_opNorm_le_of_entry_le (C := Lam₂) (by positivity) fun i j => by
      rw [Real.norm_eq_abs]; exact hH_entry_le z hz i j
  have h1_norm : ‖(1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)‖ ≤ B_mat :=
    linfty_opNorm_le_of_entry_le (C := Lam₂) (by positivity) fun i j => by
      by_cases hij : i = j
      · subst hij; simp [hLam₂_ge1]
      · simp [Matrix.one_apply_ne hij]; positivity
  -- `Hmat` is `((d+1) * C₃)`-Lipschitz on `ball 0 ρ₀`.
  have hH_lip : LipschitzOnWith (((d + 1 : ℕ) : ℝ≥0) * C₃.toNNReal) Hmat (Metric.ball 0 ρ₀) := by
    have hfd2_lip : LipschitzOnWith C₃.toNNReal (fderiv ℝ (fderiv ℝ h)) (Metric.ball 0 ρ₀) := by
      refine (convex_ball (0 : EuclideanSpace ℝ (Fin (d + 1))) ρ₀).lipschitzOnWith_of_nnNorm_fderiv_le
        (𝕜 := ℝ) (fun z hz => ?_) (fun z hz => ?_)
      · have hz1 : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 :=
          Metric.ball_subset_ball (hρ₀_le.trans (by norm_num)) hz
        exact ((hh_cd.contDiffAt (isOpen_ball.mem_nhds hz1)).fderiv_right (m := 2) (by simp)
          |>.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
      · rw [← NNReal.coe_le_coe, coe_nnNorm]
        have hnorm_eq : ‖fderiv ℝ (fderiv ℝ (fderiv ℝ h)) z‖ = ‖iteratedFDeriv ℝ 3 h z‖ := by
          rw [← norm_iteratedFDeriv_one (fderiv ℝ (fderiv ℝ h)), norm_iteratedFDeriv_fderiv,
            norm_iteratedFDeriv_fderiv]
        rw [hnorm_eq]; exact (hC3 z hz).trans (Real.le_coe_toNNReal C₃)
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [dist_eq_norm]
    have hentry : ∀ i j, ‖(Hmat x - Hmat y) i j‖ ≤ C₃.toNNReal * dist x y := fun i j => by
      simp only [Matrix.sub_apply, Hmat, Matrix.of_apply]
      let ei : EuclideanSpace ℝ (Fin (d + 1)) := EuclideanSpace.single i 1
      let ej : EuclideanSpace ℝ (Fin (d + 1)) := EuclideanSpace.single j 1
      calc ‖fderiv ℝ (fderiv ℝ h) x ei ej - fderiv ℝ (fderiv ℝ h) y ei ej‖
          = ‖(fderiv ℝ (fderiv ℝ h) x - fderiv ℝ (fderiv ℝ h) y) ei ej‖ := by simp
        _ ≤ ‖fderiv ℝ (fderiv ℝ h) x - fderiv ℝ (fderiv ℝ h) y‖ * ‖ei‖ * ‖ej‖ :=
            ContinuousLinearMap.le_opNorm₂ _ _ _
        _ ≤ (C₃.toNNReal : ℝ) * dist x y := by
            simp only [ei, ej, PiLp.norm_single, norm_one, mul_one]
            rw [← dist_eq_norm]; exact hfd2_lip.dist_le_mul x hx y hy
    have hbd := linfty_opNorm_le_of_entry_le (by positivity) hentry
    have hcoe : ((((d + 1 : ℕ) : ℝ≥0) * C₃.toNNReal : ℝ≥0) : ℝ) = ((d : ℝ) + 1) * C₃.toNNReal := by
      push_cast; ring
    rw [hcoe, mul_assoc]; exact hbd
  -- Segment-averaged adjugate matrix `a(z) = ∫₀¹ adj((1 - t) I + t H(z)) dt`.
  let a : EuclideanSpace ℝ (Fin (d + 1)) → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
    fun z => Matrix.of fun i j =>
      ∫ t in (0 : ℝ)..1, ((1 - t) • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) + t • Hmat z).adjugate i j
  have h2r_eq : 2 * r_sch = ρ₀ := by dsimp only [r_sch]; ring
  have ha_ell : TauCeti.PDE.UniformlyEllipticOn (Metric.ball 0 (2 * r_sch)) a lam_a Lam_a := by
    have hLam₂_pos : 0 < Lam₂ := lt_of_lt_of_le zero_lt_one hLam₂_ge1
    rw [h2r_eq, TauCeti.PDE.uniformlyEllipticOn_iff]
    refine ⟨div_pos (pow_pos hlam₂_pos _) hLam₂_pos,
      div_le_div₀ (by positivity) (pow_le_pow_left₀ hlam₂_pos.le (hlam₂_le1.trans hLam₂_ge1) _)
        hlam₂_pos (hlam₂_le1.trans hLam₂_ge1), fun {z} hz => ?_⟩
    have hz1 : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 :=
      Metric.ball_subset_ball (hρ₀_le.trans (by norm_num)) hz
    have h1_herm : (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ).IsHermitian := by
      simp [Matrix.IsHermitian]
    have h1_bnd : ∀ ξ : EuclideanSpace ℝ (Fin (d + 1)),
        lam₂ * ‖ξ‖ ^ 2 ≤ (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ).toQuadraticForm' ξ ∧
        (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ).toQuadraticForm' ξ ≤ Lam₂ * ‖ξ‖ ^ 2 := fun ξ => by
      have hq1 : (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ).toQuadraticForm' ξ = ‖ξ‖ ^ 2 := by
        rw [Matrix.toQuadraticForm'_apply, Matrix.one_mulVec, ← real_inner_self_eq_norm_sq,
          EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      rw [hq1]; exact ⟨by nlinarith [sq_nonneg ‖ξ‖], by nlinarith [sq_nonneg ‖ξ‖]⟩
    exact adjugate_segment_elliptic hlam₂_pos (hlam₂_le1.trans hLam₂_ge1) h1_herm (hH_symm z hz1)
      h1_bnd (fun ξ => by rw [hH_quad z hz1 ξ]; exact hHess z hz ξ)
  have ha_hol : ∀ i j, HolderOnWith Ka (1 / 2) (fun z => a z i j) (Metric.ball 0 (2 * r_sch)) := by
    intro i j
    rw [h2r_eq]
    have hH_hol : HolderOnWith (((d + 1 : ℕ) : ℝ≥0) * C₃.toNNReal * (2 * ρ₀).toNNReal ^ (1 / 2 : ℝ))
        (1 / 2) Hmat (Metric.ball 0 ρ₀) := by
      refine (hH_lip.holderOnWith.of_le (D := (2 * ρ₀).toNNReal) (fun x hx y hy => ?_) (by norm_num)).mono_const ?_
      · rw [edist_dist, ← ENNReal.ofReal_coe_nnreal]
        refine ENNReal.ofReal_le_ofReal ((dist_triangle x 0 y).trans ?_)
        rw [dist_zero_left, dist_zero_right]
        have hx' := mem_ball_zero_iff.mp hx; have hy' := mem_ball_zero_iff.mp hy
        exact (by linarith : ‖x‖ + ‖y‖ ≤ 2 * ρ₀).trans (Real.le_coe_toNNReal _)
      · exact le_of_eq (by congr 1; norm_num)
    refine TauCeti.holderOnWith_intervalIntegral_on (s := Metric.ball 0 ρ₀)
      (q := fun t z => ((1 - t) • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) + t • Hmat z).adjugate i j)
      (fun z _ => (continuous_adjugate_segment_entry 1 (Hmat z) i j).intervalIntegrable 0 1)
      fun t ht => ?_
    refine HolderOnWith.of_dist_le fun x hx y hy => ?_
    have hM_in : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) ρ₀,
        (1 - t) • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) + t • Hmat z ∈ closedBall 0 B_mat := fun z hz => by
      rw [mem_closedBall_zero_iff]
      calc ‖(1 - t) • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) + t • Hmat z‖
          ≤ ‖(1 - t) • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)‖ + ‖t • Hmat z‖ := norm_add_le _ _
        _ = (1 - t) * ‖(1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)‖ + t * ‖Hmat z‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2), Real.norm_of_nonneg ht.1]
        _ ≤ (1 - t) * B_mat + t * B_mat := by
            have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
            nlinarith [h1_norm, hH_norm z hz, ht.1]
        _ = B_mat := by ring
    have hdiff_M : dist ((1 - t) • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) + t • Hmat x)
        ((1 - t) • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) + t • Hmat y) ≤
        dist (Hmat x) (Hmat y) := by
      rw [dist_eq_norm, dist_eq_norm]
      have heq : ((1 - t) • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) + t • Hmat x) -
          ((1 - t) • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) + t • Hmat y) =
          t • (Hmat x - Hmat y) := by module
      rw [heq, norm_smul, Real.norm_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2
    have hLle : (Ladj i j : ℝ) ≤ ∑ a', ∑ b', (Ladj a' b' : ℝ) := by
      have h1 : (Ladj i j : ℝ≥0) ≤ ∑ a', ∑ b', Ladj a' b' :=
        (Finset.single_le_sum (f := fun b' => Ladj i b') (fun _ _ => zero_le)
          (Finset.mem_univ j)).trans
          (Finset.single_le_sum (f := fun a' => ∑ b', Ladj a' b') (fun _ _ => zero_le)
            (Finset.mem_univ i))
      exact_mod_cast h1
    have h1 := (hLadj i j).dist_le_mul _ (hM_in x hx) _ (hM_in y hy)
    have h2 := hH_hol.dist_le hx hy
    calc dist (((1 - t) • 1 + t • Hmat x).adjugate i j) (((1 - t) • 1 + t • Hmat y).adjugate i j)
        ≤ (Ladj i j : ℝ) * dist (Hmat x) (Hmat y) := h1.trans (mul_le_mul_of_nonneg_left hdiff_M (NNReal.coe_nonneg _))
      _ ≤ (Ladj i j : ℝ) * ((((d + 1 : ℕ) : ℝ≥0) * C₃.toNNReal * (2 * ρ₀).toNNReal ^ (1 / 2 : ℝ) : ℝ≥0) *
            dist x y ^ ((1 / 2 : ℝ≥0) : ℝ)) := mul_le_mul_of_nonneg_left h2 (NNReal.coe_nonneg _)
      _ ≤ (Ka : ℝ) * dist x y ^ ((1 / 2 : ℝ≥0) : ℝ) := by
          dsimp only [Ka]; push_cast
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hLle (by positivity)) (by positivity)
  -- `e` solves `∑ i j, a z i j * ∂_i ∂_j e z = 0` on `ball 0 (2 * r_sch)`.
  have he_pde : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) (2 * r_sch),
      ∑ i, ∑ j, a z i j • fderiv ℝ (fderiv ℝ e) z
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        fderiv ℝ e z 0 + (0 : ℝ) * e z = 0 := fun z hz => by
    simp only [map_zero, add_zero, zero_mul]
    have hz1 : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 :=
      Metric.ball_subset_ball (by dsimp only [r_sch]; linarith) hz
    have h1_herm : (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ).IsHermitian := by
      simp [Matrix.IsHermitian]
    have hdet_sub := adjugate_segment_det_sub h1_herm (hH_symm z hz1)
    rw [hH_det z hz1, Matrix.det_one, sub_self] at hdet_sub
    rw [hdet_sub]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [a, Matrix.of_apply, smul_eq_mul]
    congr 1
    -- `∂_i ∂_j e z = Hmat z i j - (1 : Matrix) i j`.
    have he_f2 : fderiv ℝ (fderiv ℝ e) z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
        fderiv ℝ (fderiv ℝ h) z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
        fderiv ℝ (fderiv ℝ q) z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
      have hcd2_h : ContDiffAt ℝ 2 h z := hh_cd2.contDiffAt (isOpen_ball.mem_nhds hz1)
      have hcd2_q : ContDiffAt ℝ 2 q z := (hq_cd.of_le (by simp)).contDiffAt
      have hf1_ev : fderiv ℝ e =ᶠ[𝓝 z] fun w => fderiv ℝ h w - fderiv ℝ q w := by
        filter_upwards [isOpen_ball.mem_nhds hz1] with w hw
        have hdh := (hh_cd2.contDiffAt (isOpen_ball.mem_nhds hw)).differentiableAt two_ne_zero
        have hdq := (hq_cd.of_le (by simp)).differentiable two_ne_zero w
        exact (hdh.hasFDerivAt.sub hdq.hasFDerivAt).fderiv
      have hd_h1 := ((hcd2_h.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
      have hd_q1 := ((hcd2_q.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
      rw [hf1_ev.fderiv_eq,
        show (fun w => fderiv ℝ h w - fderiv ℝ q w) = fderiv ℝ h - fderiv ℝ q from rfl,
        (hd_h1.sub hd_q1).fderiv]
      rfl
    have hq_ij : fderiv ℝ (fderiv ℝ q) z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
        (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) i j := by
      have h1 : fderiv ℝ (fderiv ℝ q) z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
          ⟪fderiv ℝ (∇ q) z (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫ := by
        rw [TauCeti.fderiv_gradient, TauCeti.inner_hessianOperator_left]
      rw [h1, hq_hess z, ContinuousLinearMap.id_apply]
      by_cases hij : i = j
      · subst hij; simp
      · simp [Matrix.one_apply_ne hij, PiLp.inner_apply, hij]
    rw [he_f2, hq_ij]; rfl
  have hK0 : HolderOnWith (0 : ℝ≥0) (1 / 2)
      (fun z => ∑ i, ∑ j, a z i j • fderiv ℝ (fderiv ℝ e) z
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        fderiv ℝ e z 0 + (0 : ℝ) * e z) (Metric.ball 0 (2 * r_sch)) := by
    intro x hx y hy
    simp only [he_pde x hx, he_pde y hy, edist_self, zero_le]
  -- Apply the scaled interior Schauder estimate!
  have hHol_e : HolderOnWith (C_sch * M_e).toNNReal (1 / 2) (iteratedFDeriv ℝ 2 e)
      (Metric.closedBall 0 r_sch) := by
    have hKb0 : HolderOnWith (0 : ℝ≥0) (1 / 2) (fun _ : EuclideanSpace ℝ (Fin (d + 1)) =>
        (0 : EuclideanSpace ℝ (Fin (d + 1)))) (Metric.ball 0 (2 * r_sch)) := fun _ _ _ _ => by simp
    have hKc0 : HolderOnWith (0 : ℝ≥0) (1 / 2) (fun _ : EuclideanSpace ℝ (Fin (d + 1)) =>
        (0 : ℝ)) (Metric.ball 0 (2 * r_sch)) := fun _ _ _ _ => by simp
    have h := hSchauder (Kb := 0) (Mb := 0) (Kc := 0) (Mc := 0) hr_sch_pos ha_ell ha_hol
      (Real.le_coe_toNNReal _) hKb0 (fun _ _ => by simp) (by simp) (by simp)
      hKc0 (fun _ _ => by simp) (by simp) (by simp) he_cd2 he_abs hK0
    refine h.mono_const ?_
    rw [← NNReal.coe_le_coe]
    simp only [NNReal.coe_zero, add_zero, C_sch]
    rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal M_e hMe_nn,
      Real.coe_toNNReal _ (by positivity)]
    have hexp : -(2 + ((1 / 2 : ℝ≥0) : ℝ)) = -(5 / 2 : ℝ) := by norm_num
    rw [hexp]; exact le_of_eq (by ring)
  -- Interpolation gives `‖iteratedFDeriv ℝ 2 e 0‖ ≤ C_hess * M_e`.
  have hD2e_0 : ‖iteratedFDeriv ℝ 2 e 0‖ ≤ C_hess * M_e := by
    have hint := hHol_e.norm_iteratedFDeriv_two_le_of_contDiffOn isOpen_ball he_cd2
      (closedBall_subset_ball (by linarith : r_sch < 2 * r_sch))
      (M := M_e) (fun y hy => by
        rw [Real.norm_eq_abs]
        exact hh_close y (closedBall_subset_ball (by dsimp only [r_sch]; linarith) hy))
      (x := 0) (ε := r_sch / 2) (half_pos hr_sch_pos)
      (by rw [show 2 * (r_sch / 2) = r_sch by ring])
    rw [Real.coe_toNNReal _ (by positivity)] at hint
    have hcoe : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
    rw [hcoe] at hint
    calc ‖iteratedFDeriv ℝ 2 e 0‖
        ≤ 2 * M_e / (r_sch / 2) ^ 2 + 3 * (C_sch * M_e) * (r_sch / 2) ^ (1 / 2 : ℝ) := hint
      _ = C_hess * M_e := by dsimp only [C_hess]; ring
  -- Relate `‖fderiv ℝ (∇ h) 0 - id‖ = ‖iteratedFDeriv ℝ 2 e 0‖`.
  have hnorm_eq : ‖fderiv ℝ (∇ h) 0 - ContinuousLinearMap.id ℝ _‖ = ‖iteratedFDeriv ℝ 2 e 0‖ := by
    have he1 : fderiv ℝ e =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin (d + 1)))]
        fun z => (toDual ℝ _).toContinuousLinearEquiv.toContinuousLinearMap (∇ h z - z) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with z hz
      have hdh := (hh_cd2.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt two_ne_zero
      have hdq := (hq_cd.of_le (by simp)).differentiable two_ne_zero z
      have heq_f : fderiv ℝ e z = fderiv ℝ h z - fderiv ℝ q z :=
        (hdh.hasFDerivAt.sub hdq.hasFDerivAt).fderiv
      rw [heq_f, hdh.hasGradientAt.hasFDerivAt.fderiv, hdq.hasGradientAt.hasFDerivAt.fderiv]
      ext v
      simp [toDual_apply_apply, hq_grad z]
    have hfd_e : fderiv ℝ (fderiv ℝ e) 0 =
        (toDual ℝ (EuclideanSpace ℝ (Fin (d + 1)))).toContinuousLinearEquiv.toContinuousLinearMap.comp
          (fderiv ℝ (∇ h) 0 - ContinuousLinearMap.id ℝ _) := by
      have hgrad_h_diff : DifferentiableAt ℝ (∇ h) 0 :=
        ((toDual ℝ _).symm.contDiff.contDiffAt.comp 0
          ((hh_cd2.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).fderiv_right
            (m := 1) (by norm_num))).differentiableAt one_ne_zero
      rw [he1.fderiv_eq]
      exact ((toDual ℝ (EuclideanSpace ℝ (Fin (d + 1)))).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp 0
        (hgrad_h_diff.hasFDerivAt.sub (hasFDerivAt_id 0))).fderiv
    have hnorm_comp : ∀ L : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1)),
        ‖(toDual ℝ (EuclideanSpace ℝ (Fin (d + 1)))).toContinuousLinearEquiv.toContinuousLinearMap.comp L‖ =
          ‖L‖ := fun L => by
      refine ContinuousLinearMap.opNorm_eq_of_bounds (ContinuousLinearMap.opNorm_nonneg L)
        (fun v => ?_) (fun N hN hv => ?_)
      · rw [ContinuousLinearMap.comp_apply]
        change ‖(toDual ℝ (EuclideanSpace ℝ (Fin (d + 1)))) (L v)‖ ≤ _
        exact (LinearIsometryEquiv.norm_map (toDual ℝ (EuclideanSpace ℝ (Fin (d + 1)))) (L v)).le.trans (L.le_opNorm v)
      · refine ContinuousLinearMap.opNorm_le_bound L hN fun v => ?_
        have hv' := hv v
        rw [ContinuousLinearMap.comp_apply] at hv'
        change ‖(toDual ℝ (EuclideanSpace ℝ (Fin (d + 1)))) (L v)‖ ≤ N * ‖v‖ at hv'
        rwa [LinearIsometryEquiv.norm_map (toDual ℝ (EuclideanSpace ℝ (Fin (d + 1)))) (L v)] at hv'
    rw [← norm_iteratedFDeriv_fderiv (f := e), norm_iteratedFDeriv_one, hfd_e, hnorm_comp]
  refine ⟨fun z hz ξ => (hHess z hz ξ).2, hnorm_eq ▸ hD2e_0, fun y hy => ?_⟩
  -- Second-order Taylor bound for `e` on `closedBall 0 (ρ₀ / 2)`!
  have hH_ff : HolderOnWith (C_sch * M_e).toNNReal (1 / 2) (fderiv ℝ (fderiv ℝ e))
      (Metric.closedBall 0 r_sch) :=
    (TauCeti.holderOnWith_fderiv_fderiv_iff_iteratedFDeriv_two e).2 hHol_e
  obtain ⟨hd1, hd2⟩ := he_cd2.hasFDerivWithinAt_fderiv_and_fderiv_fderiv isOpen_ball
    (closedBall_subset_ball (by linarith : r_sch < 2 * r_sch))
  have htay := hH_ff.norm_image_sub_sub_sub_le_of_hasFDerivWithinAt hd1 hd2
    (x := 0) (w := y)
    ((convex_closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) r_sch).segment_subset
      (mem_closedBall_self hr_sch_pos.le) (by simpa using hy))
  simp only [zero_add, Real.norm_eq_abs, smul_eq_mul] at htay
  rw [Real.coe_toNNReal _ (by positivity)] at htay
  have hexp : (2 : ℝ) + ((1 / 2 : ℝ≥0) : ℝ) = 5 / 2 := by norm_num
  rw [hexp] at htay
  -- Simplify `e y - e 0 - D e(0) y - (1/2) D² e(0) y y = h y - (h 0 + ⟪∇ h 0, y⟫ + (1/2) ⟪D² h(0) y, y⟫)`!
  have hrewrite : e y - e 0 - fderiv ℝ e 0 y - (2 : ℝ)⁻¹ * fderiv ℝ (fderiv ℝ e) 0 y y =
      h y - (h 0 + ⟪∇ h 0, y⟫ + (1 / 2 : ℝ) * ⟪fderiv ℝ (∇ h) 0 y, y⟫) := by
    have hdh0 := (hh_cd2.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).differentiableAt two_ne_zero
    have hdq0 := (hq_cd.of_le (by simp)).differentiable two_ne_zero 0
    have hfe0 : fderiv ℝ e 0 y = ⟪∇ h 0, y⟫ := by
      have heq_f : fderiv ℝ e 0 = fderiv ℝ h 0 - fderiv ℝ q 0 :=
        (hdh0.hasFDerivAt.sub hdq0.hasFDerivAt).fderiv
      rw [heq_f]
      change fderiv ℝ h 0 y - fderiv ℝ q 0 y = ⟪∇ h 0, y⟫
      rw [hdh0.hasGradientAt.hasFDerivAt.fderiv, hdq0.hasGradientAt.hasFDerivAt.fderiv,
        toDual_apply_apply, toDual_apply_apply, hq_grad 0, inner_zero_left, sub_zero]
    have hf2e0 : fderiv ℝ (fderiv ℝ e) 0 y y = ⟪fderiv ℝ (∇ h) 0 y, y⟫ - ‖y‖ ^ 2 := by
      have hgrad_h_diff : DifferentiableAt ℝ (∇ h) 0 :=
        ((toDual ℝ _).symm.contDiff.contDiffAt.comp 0
          ((hh_cd2.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).fderiv_right
            (m := 1) (by norm_num))).differentiableAt one_ne_zero
      have he1 : fderiv ℝ e =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin (d + 1)))]
          fun z => (toDual ℝ _) (∇ h z - z) := by
        filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with z hz
        have hdh := (hh_cd2.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt two_ne_zero
        have hdq := (hq_cd.of_le (by simp)).differentiable two_ne_zero z
        have heq_f : fderiv ℝ e z = fderiv ℝ h z - fderiv ℝ q z :=
          (hdh.hasFDerivAt.sub hdq.hasFDerivAt).fderiv
        rw [heq_f, hdh.hasGradientAt.hasFDerivAt.fderiv, hdq.hasGradientAt.hasFDerivAt.fderiv]
        ext v; simp [toDual_apply_apply, hq_grad z]
      have hfd_e : fderiv ℝ (fderiv ℝ e) 0 =
          (toDual ℝ _).toContinuousLinearEquiv.toContinuousLinearMap.comp
            (fderiv ℝ (∇ h) 0 - ContinuousLinearMap.id ℝ _) := by
        rw [he1.fderiv_eq]
        exact ((toDual ℝ _).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp 0
          (hgrad_h_diff.hasFDerivAt.sub (hasFDerivAt_id 0))).fderiv
      rw [hfd_e]
      change (toDual ℝ _) (fderiv ℝ (∇ h) 0 y - y) y = _
      rw [toDual_apply_apply, inner_sub_left, real_inner_self_eq_norm_sq]
    rw [hfe0, hf2e0]; simp only [e, q, norm_zero, zero_pow two_ne_zero, mul_zero, sub_zero]; ring
  rwa [hrewrite] at htay

end LinearizedSchauder

/-! ### Section 4: Caffarelli Unit-Ball Affine Renormalization Iteration -/

section UnitBallIteration

variable {d : ℕ}

local notation "Ed" => EuclideanSpace ℝ (Fin (d + 1))

set_option maxHeartbeats 1200000 in
/-- **Caffarelli's unit-ball affine renormalization iteration**: there exist universal constants
`δ_* > 0`, `η_* > 0`, `s_* ∈ (0, 1/4]`, and `C_q > 0` (depending only on the dimension `d + 1`)
such that any globally convex `C¹` function `v : Ed → ℝ` with `v 0 = 0`, `∇ v 0 = 0`,
`MA_v = g · vol`, `|v z - (1/2) ‖z‖²| ≤ δ_*` on `closedBall 0 1`, and `|g z - 1| ≤ η_* ‖z‖` on
`ball 0 1` satisfies the quadratic upper bound `v y ≤ C_q ‖y‖²` for all `y ∈ closedBall 0 (s_* / 2)`. -/
theorem exists_quad_upper_of_near_quadratic_mongeAmpere (d : ℕ) :
    ∃ (δ_star η_star s_star C_q : ℝ),
      0 < δ_star ∧ 0 < η_star ∧ 0 < s_star ∧ s_star ≤ 1 / 4 ∧ 0 < C_q ∧
      ∀ {v g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ},
        ConvexOn ℝ Set.univ v →
        ContDiff ℝ 1 v →
        v 0 = 0 →
        ∇ v 0 = 0 →
        TauCeti.mongeAmpereMeasure volume (fun y => (v y : EReal)) =
          volume.withDensity (fun y => ENNReal.ofReal (g y)) →
        (∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
          |v z - (1 / 2 : ℝ) * ‖z‖ ^ 2| ≤ δ_star) →
        (∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, |g z - 1| ≤ η_star * ‖z‖) →
        ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) (s_star / 2),
          v y ≤ C_q * ‖y‖ ^ 2 := by
  obtain ⟨ρ₀, δ_pog, Lam₂, C_hess, C_sch, hρ₀_pos, hρ₀_le, hδ_pog_pos, hLam₂_ge1, hC_hess_nn,
    hC_sch_nn, hSchTay⟩ := exists_const_det_ball_schauder_taylor d
  -- Comparison constant from `exists_smooth_const_det_approx` with `L = 2, c = 1, c_hi = 1, R = 1, K_ratio = 1`.
  set C_comp : ℝ := (2 / 2 + 1 + (1 : ℝ) ^ (((d + 1 : ℕ) : ℝ)⁻¹) / 2 + 1) * 1 + 1
  have hC_comp_pos : 0 < C_comp := by dsimp only [C_comp]; positivity
  -- Choose fixed step scale `s_star ∈ (0, min (ρ₀ / 4) (1 / 4)]` so `2^(7/2) * C_sch * √s_star ≤ 1 / 4`.
  set s_star : ℝ := min (ρ₀ / 4) (min (1 / 4) ((1 / (64 * (C_sch + 1))) ^ 2))
  have hs_pos : 0 < s_star := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  have hs_le_ρ : s_star ≤ ρ₀ / 4 := min_le_left _ _
  have hs_le_q : s_star ≤ 1 / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hs_sch : 16 * C_sch * Real.sqrt s_star ≤ 1 / 4 := by
    have h1 : s_star ≤ (1 / (64 * (C_sch + 1))) ^ 2 := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : Real.sqrt s_star ≤ 1 / (64 * (C_sch + 1)) := by
      have := Real.sqrt_le_sqrt h1; rwa [Real.sqrt_sq (by positivity)] at this
    calc 16 * C_sch * Real.sqrt s_star
        ≤ 16 * C_sch * (1 / (64 * (C_sch + 1))) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ 16 * (C_sch + 1) * (1 / (64 * (C_sch + 1))) := by gcongr; linarith
      _ = 1 / 4 := by field_simp; ring
  -- Choose initial quadratic proximity `δ_star` so `‖B_k‖, ‖B_k⁻¹‖ ≤ 2` for all `k`.
  set δ_star : ℝ := min (δ_pog / 4) (min (1 / 32) (1 / (16 * (C_hess + 1))))
  have hδ_pos : 0 < δ_star := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  have hδ_pog : 2 * δ_star ≤ δ_pog := by linarith [min_le_left (δ_pog / 4) (min (1 / 32) (1 / (16 * (C_hess + 1))))]
  have hδ_32 : δ_star ≤ 1 / 32 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_hess : 4 * C_hess * δ_star ≤ 1 / 4 := by
    have h1 : δ_star ≤ 1 / (16 * (C_hess + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    calc 4 * C_hess * δ_star
        ≤ 4 * C_hess * (1 / (16 * (C_hess + 1))) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ 4 * (C_hess + 1) * (1 / (16 * (C_hess + 1))) := by gcongr; linarith
      _ = 1 / 4 := by field_simp; ring
  -- Choose `η_star` so `2 * η_star ≤ 1/2` and comparison + gradient errors are absorbed into `δ_star / 4`.
  set η_0 : ℝ := min (1 / 4) (min (δ_star * s_star ^ 2 / (16 * C_comp))
    ((δ_star * s_star) ^ 2 / (1024 * Lam₂ * C_comp)))
  have hη₀_pos : 0 < η_0 := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  set η_star : ℝ := η_0 / 2
  have hη_pos : 0 < η_star := half_pos hη₀_pos
  set C_q : ℝ := 4 / s_star ^ 2
  refine ⟨δ_star, η_star, s_star, C_q, hδ_pos, hη_pos, hs_pos, hs_le_q, by positivity, ?_⟩
  intro v g hv_conv hv_cd hv0 hgrad0 hMA hv_init hg_lip
  -- Helper: given `B : Ed ≃L[ℝ] Ed` with `det B = 1`, `‖B‖ ≤ 2`, `‖B.symm‖ ≤ 2`, `s^k ‖B‖ ≤ 1`,
  -- produce the next step `M` so `B ∘ M` improves the quadratic error from `δ_star / 2^k` to `δ_star / 2^{k+1}`.
  have hstep : ∀ (k : ℕ) (B : EuclideanSpace ℝ (Fin (d + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (d + 1))),
      LinearMap.det (B.toLinearEquiv : EuclideanSpace ℝ (Fin (d + 1)) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin (d + 1))) = 1 →
      ‖(B : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1)))‖ ≤ 2 →
      ‖(B.symm : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1)))‖ ≤ 2 →
      (s_star ^ k) * ‖(B : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1)))‖ ≤ 1 →
      (∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        |v ((s_star ^ k) • B z) / (s_star ^ k) ^ 2 - (1 / 2 : ℝ) * ‖z‖ ^ 2| ≤
          δ_star * (1 / 2 : ℝ) ^ k) →
      ∃ M : EuclideanSpace ℝ (Fin (d + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (d + 1)),
        LinearMap.det (M.toLinearEquiv : EuclideanSpace ℝ (Fin (d + 1)) →ₗ[ℝ]
          EuclideanSpace ℝ (Fin (d + 1))) = 1 ∧
        ‖(M : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1))) -
          ContinuousLinearMap.id ℝ _‖ ≤ 2 * C_hess * (δ_star * (1 / 2 : ℝ) ^ k) ∧
        ‖(M.symm : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1))) -
          ContinuousLinearMap.id ℝ _‖ ≤ 2 * C_hess * (δ_star * (1 / 2 : ℝ) ^ k) ∧
        ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
          |v ((s_star ^ (k + 1)) • (M.trans B) z) / (s_star ^ (k + 1)) ^ 2 - (1 / 2 : ℝ) * ‖z‖ ^ 2| ≤
            δ_star * (1 / 2 : ℝ) ^ (k + 1) := by
    intro k B hdetB hB_le hBi_le hskB_le hvk_close
    set sk : ℝ := s_star ^ k
    have hsk_pos : 0 < sk := pow_pos hs_pos k
    set δk : ℝ := δ_star * (1 / 2 : ℝ) ^ k
    set ηk : ℝ := η_0 * (1 / 4 : ℝ) ^ k
    have hδk_pos : 0 < δk := by positivity
    have hηk_pos : 0 < ηk := by positivity
    have h14_le_12 : (1 / 4 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ k :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) k
    have hηk_le_half : ηk ≤ 1 / 2 := by
      have h1 : (1 / 4 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have h2 : η_0 ≤ 1 / 4 := min_le_left _ _
      nlinarith
    have hCη_le : C_comp * ηk ≤ δk * s_star ^ 2 / 16 := by
      have h1 : η_0 ≤ δ_star * s_star ^ 2 / (16 * C_comp) :=
        (min_le_right _ _).trans (min_le_left _ _)
      have h2 : C_comp * η_0 ≤ δ_star * s_star ^ 2 / 16 := by
        have := mul_le_mul_of_nonneg_left h1 hC_comp_pos.le
        rwa [show C_comp * (δ_star * s_star ^ 2 / (16 * C_comp)) = δ_star * s_star ^ 2 / 16 by
          field_simp [hC_comp_pos.ne']] at this
      calc C_comp * ηk = (C_comp * η_0) * (1 / 4 : ℝ) ^ k := by dsimp only [ηk]; ring
        _ ≤ (δ_star * s_star ^ 2 / 16) * (1 / 2 : ℝ) ^ k :=
            mul_le_mul h2 h14_le_12 (by positivity) (by positivity)
        _ = δk * s_star ^ 2 / 16 := by dsimp only [δk]; ring
    have hCη_le_δk : C_comp * ηk ≤ δk := by
      have hs2 : s_star ^ 2 ≤ 1 := by nlinarith
      nlinarith
    let vk : EuclideanSpace ℝ (Fin (d + 1)) → ℝ := fun z => v (sk • B z) / sk ^ 2
    have hvk_conv : ConvexOn ℝ Set.univ vk := by
      refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
      have h1 := hv_conv.2 (mem_univ (sk • B x)) (mem_univ (sk • B y)) ha hb hab
      have hlin : sk • B (a • x + b • y) = a • (sk • B x) + b • (sk • B y) := by
        simp only [map_add, map_smul, smul_add, smul_smul]; congr 1 <;> ring_nf
      dsimp only [vk]; rw [hlin, smul_eq_mul, smul_eq_mul, div_le_iff₀ (sq_pos_of_pos hsk_pos)]
      simp only [smul_eq_mul] at h1
      have : (a * (v (sk • B x) / sk ^ 2) + b * (v (sk • B y) / sk ^ 2)) * sk ^ 2 =
          a * v (sk • B x) + b * v (sk • B y) := by field_simp [hsk_pos.ne']
      linarith
    have hvk_cont : Continuous vk :=
      (hv_cd.continuous.comp ((B.continuous).const_smul sk)).div_const (sk ^ 2)
    have hvk_nn : ∀ z, 0 ≤ vk z := fun z => by
      have h1 := PaperLib.MongeAmpere.inner_grad_le_sub_of_convex hv_conv
        (hv_cd.differentiable one_ne_zero 0) (y := sk • B z)
      rw [hgrad0, inner_zero_left, hv0, sub_zero] at h1
      exact div_nonneg h1 (sq_nonneg sk)
    have hvk0 : vk 0 = 0 := by simp [vk, hv0]
    have hvk_bnd : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        0 ≤ vk z ∧ vk z ≤ 2 / 2 := fun z hz => by
      refine ⟨hvk_nn z, ?_⟩
      have hcl := (abs_le.mp (hvk_close z hz)).2
      have hzn : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
      have hsq : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
      have hhalf : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      nlinarith
    -- Compute Monge–Ampère bounds for `vk` on `ball 0 1`: `(1 - ηk) ≤ MA_{vk} ≤ (1 + ηk)`.
    let Taff : EuclideanSpace ℝ (Fin (d + 1)) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
      ((LinearEquiv.smulOfNeZero ℝ _ sk hsk_pos.ne').trans B.toLinearEquiv).toAffineEquiv
    have hTaff_apply : ∀ z, Taff z = sk • B z := fun z => by
      simp [Taff, map_smul]
    have hTaff_det : LinearMap.det (Taff.linear : EuclideanSpace ℝ (Fin (d + 1)) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin (d + 1))) = sk ^ (d + 1) := by
      have hlin : (Taff.linear : EuclideanSpace ℝ (Fin (d + 1)) →ₗ[ℝ]
          EuclideanSpace ℝ (Fin (d + 1))) =
          (B.toLinearEquiv : EuclideanSpace ℝ (Fin (d + 1)) →ₗ[ℝ]
            EuclideanSpace ℝ (Fin (d + 1))).comp (sk • LinearMap.id) := by
        refine LinearMap.ext fun z => ?_
        change B (sk • z) = B (sk • z)
        rfl
      rw [hlin, LinearMap.det_comp, hdetB, one_mul, LinearMap.det_smul, LinearMap.det_id,
        mul_one, finrank_euclideanSpace_fin]
    have hTaff_abs_det : |LinearMap.det (Taff.linear : EuclideanSpace ℝ (Fin (d + 1)) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin (d + 1)))| = sk ^ (d + 1) := by
      rw [hTaff_det, abs_of_pos (pow_pos hsk_pos _)]
    have hg_Taff : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        1 - ηk ≤ g (Taff z) ∧ g (Taff z) ≤ 1 + ηk := fun z hz => by
      have hzn : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      have hsk_le : sk ≤ (1 / 4 : ℝ) ^ k := pow_le_pow_left₀ hs_pos.le hs_le_q k
      have hTz_norm : ‖Taff z‖ < 2 * (1 / 4 : ℝ) ^ k := by
        rw [hTaff_apply, norm_smul, Real.norm_of_nonneg hsk_pos.le]
        calc sk * ‖B z‖ ≤ sk * (2 * ‖z‖) :=
              mul_le_mul_of_nonneg_left ((B.toContinuousLinearMap.le_opNorm z).trans
                (mul_le_mul_of_nonneg_right hB_le (norm_nonneg z))) hsk_pos.le
          _ < sk * 2 := by nlinarith
          _ ≤ (1 / 4 : ℝ) ^ k * 2 := by nlinarith
          _ = 2 * (1 / 4 : ℝ) ^ k := by ring
      have hTz_ball : Taff z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 := by
        rw [mem_ball_zero_iff, hTaff_apply, norm_smul, Real.norm_of_nonneg hsk_pos.le]
        calc sk * ‖B z‖ ≤ sk * (‖B.toContinuousLinearMap‖ * ‖z‖) :=
              mul_le_mul_of_nonneg_left (B.toContinuousLinearMap.le_opNorm z) hsk_pos.le
          _ = (sk * ‖B.toContinuousLinearMap‖) * ‖z‖ := by ring
          _ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hskB_le (norm_nonneg z)
          _ < 1 := by linarith
      have h1 := hg_lip (Taff z) hTz_ball
      have h2 : η_star * ‖Taff z‖ ≤ ηk := by
        dsimp only [η_star, ηk]; nlinarith
      have h3 := abs_le.mp (h1.trans h2)
      exact ⟨by linarith, by linarith⟩
    have hMA_vk_apply : ∀ {s : Set (EuclideanSpace ℝ (Fin (d + 1)))}, MeasurableSet s →
        TauCeti.mongeAmpereMeasure volume (fun y => (vk y : EReal)) s =
        ENNReal.ofReal ((sk ^ (d + 1))⁻¹) * ∫⁻ w in Taff '' s, ENNReal.ofReal (g w) ∂volume := by
      intro s hs
      have hvk_eq : (fun y : EuclideanSpace ℝ (Fin (d + 1)) => (vk y : EReal)) =
          fun y => (((sk ^ 2)⁻¹ : ℝ) : EReal) * ((fun w => (v w : EReal)) ∘ Taff) y := funext fun y => by
        simp [vk, hTaff_apply, div_eq_inv_mul, EReal.coe_mul]
      rw [hvk_eq, TauCeti.mongeAmpereMeasure_mul_of_pos volume ((fun w => (v w : EReal)) ∘ Taff)
        (inv_pos.mpr (sq_pos_of_pos hsk_pos)),
        smul_apply, smul_eq_mul, TauCeti.mongeAmpereMeasure_comp_affineEquiv_apply volume _ Taff hs,
        hTaff_abs_det, finrank_euclideanSpace_fin, hMA]
      have hTs_meas : MeasurableSet (Taff '' s) := by
        rw [show Taff '' s = Taff.symm ⁻¹' s from Taff.toEquiv.image_eq_preimage_symm s]
        exact hs.preimage (Taff.symm.continuous_of_finiteDimensional.measurable)
      rw [withDensity_apply _ hTs_meas, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      have hpow : ((sk ^ 2)⁻¹) ^ (d + 1) * sk ^ (d + 1) = (sk ^ (d + 1))⁻¹ := by
        rw [inv_pow, ← pow_mul, show 2 * (d + 1) = (d + 1) + (d + 1) by omega, pow_add]
        field_simp [hsk_pos.ne']
      exact hpow
    have hvol_Taff : ∀ (s : Set (EuclideanSpace ℝ (Fin (d + 1)))),
        volume (Taff '' s) = ENNReal.ofReal (sk ^ (d + 1)) * volume s := fun s => by
      rw [Measure.addHaar_image_affineEquiv volume Taff s, hTaff_abs_det]
    have hMA_low : (volume.restrict (Metric.ball 0 1)).withDensity
        (fun _ => ENNReal.ofReal ((1 - 1 * ηk) * 1)) ≤
        (TauCeti.mongeAmpereMeasure volume (fun y => (vk y : EReal))).restrict (Metric.ball 0 1) := by
      refine Measure.le_iff.2 fun s hs => ?_
      rw [withDensity_apply _ hs, Measure.restrict_apply hs, Measure.restrict_restrict hs,
        setLIntegral_const, hMA_vk_apply (hs.inter measurableSet_ball)]
      have hmeas_img : MeasurableSet (Taff '' (s ∩ Metric.ball 0 1)) := by
        rw [show Taff '' (s ∩ Metric.ball 0 1) = Taff.symm ⁻¹' (s ∩ Metric.ball 0 1) from
          Taff.toEquiv.image_eq_preimage_symm _]
        exact (hs.inter measurableSet_ball).preimage (Taff.symm.continuous_of_finiteDimensional.measurable)
      have hint_ge : ENNReal.ofReal (1 - ηk) * volume (Taff '' (s ∩ Metric.ball 0 1)) ≤
          ∫⁻ w in Taff '' (s ∩ Metric.ball 0 1), ENNReal.ofReal (g w) ∂volume := by
        rw [← setLIntegral_const]
        refine setLIntegral_mono' hmeas_img ?_
        rintro _ ⟨z, hz, rfl⟩
        exact ENNReal.ofReal_le_ofReal (hg_Taff z hz.2).1
      have hcancel : ENNReal.ofReal (sk ^ (d + 1))⁻¹ * ENNReal.ofReal (sk ^ (d + 1)) = 1 := by
        rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (pow_pos hsk_pos _).ne', ENNReal.ofReal_one]
      calc ENNReal.ofReal ((1 - 1 * ηk) * 1) * volume (s ∩ Metric.ball 0 1)
          = ENNReal.ofReal (sk ^ (d + 1))⁻¹ * (ENNReal.ofReal (1 - ηk) *
              (ENNReal.ofReal (sk ^ (d + 1)) * volume (s ∩ Metric.ball 0 1))) := by
            simp only [one_mul, mul_one]
            calc ENNReal.ofReal (1 - ηk) * volume (s ∩ Metric.ball 0 1)
                = (ENNReal.ofReal (sk ^ (d + 1))⁻¹ * ENNReal.ofReal (sk ^ (d + 1))) *
                    (ENNReal.ofReal (1 - ηk) * volume (s ∩ Metric.ball 0 1)) := by
                  rw [hcancel, one_mul]
              _ = ENNReal.ofReal (sk ^ (d + 1))⁻¹ * (ENNReal.ofReal (1 - ηk) *
                    (ENNReal.ofReal (sk ^ (d + 1)) * volume (s ∩ Metric.ball 0 1))) := by ring
        _ = ENNReal.ofReal (sk ^ (d + 1))⁻¹ * (ENNReal.ofReal (1 - ηk) *
              volume (Taff '' (s ∩ Metric.ball 0 1))) := by rw [hvol_Taff]
        _ ≤ ENNReal.ofReal (sk ^ (d + 1))⁻¹ *
              ∫⁻ w in Taff '' (s ∩ Metric.ball 0 1), ENNReal.ofReal (g w) ∂volume := by gcongr
    have hMA_high : (TauCeti.mongeAmpereMeasure volume (fun y => (vk y : EReal))).restrict
        (Metric.ball 0 1) ≤
        (volume.restrict (Metric.ball 0 1)).withDensity
          (fun _ => ENNReal.ofReal ((1 + 1 * ηk) * 1)) := by
      refine Measure.le_iff.2 fun s hs => ?_
      rw [withDensity_apply _ hs, Measure.restrict_apply hs, Measure.restrict_restrict hs,
        setLIntegral_const, hMA_vk_apply (hs.inter measurableSet_ball)]
      have hmeas_img : MeasurableSet (Taff '' (s ∩ Metric.ball 0 1)) := by
        rw [show Taff '' (s ∩ Metric.ball 0 1) = Taff.symm ⁻¹' (s ∩ Metric.ball 0 1) from
          Taff.toEquiv.image_eq_preimage_symm _]
        exact (hs.inter measurableSet_ball).preimage (Taff.symm.continuous_of_finiteDimensional.measurable)
      have hint_le : ∫⁻ w in Taff '' (s ∩ Metric.ball 0 1), ENNReal.ofReal (g w) ∂volume ≤
          ENNReal.ofReal (1 + ηk) * volume (Taff '' (s ∩ Metric.ball 0 1)) := by
        rw [← setLIntegral_const]
        refine setLIntegral_mono' hmeas_img ?_
        rintro _ ⟨z, hz, rfl⟩
        exact ENNReal.ofReal_le_ofReal (hg_Taff z hz.2).2
      have hcancel : ENNReal.ofReal (sk ^ (d + 1))⁻¹ * ENNReal.ofReal (sk ^ (d + 1)) = 1 := by
        rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (pow_pos hsk_pos _).ne', ENNReal.ofReal_one]
      calc ENNReal.ofReal (sk ^ (d + 1))⁻¹ *
            ∫⁻ w in Taff '' (s ∩ Metric.ball 0 1), ENNReal.ofReal (g w) ∂volume
          ≤ ENNReal.ofReal (sk ^ (d + 1))⁻¹ *
              (ENNReal.ofReal (1 + ηk) * volume (Taff '' (s ∩ Metric.ball 0 1))) := by gcongr
        _ = ENNReal.ofReal (sk ^ (d + 1))⁻¹ *
              (ENNReal.ofReal (1 + ηk) * (ENNReal.ofReal (sk ^ (d + 1)) * volume (s ∩ Metric.ball 0 1))) := by
            rw [hvol_Taff]
        _ = ENNReal.ofReal ((1 + 1 * ηk) * 1) * volume (s ∩ Metric.ball 0 1) := by
            simp only [one_mul, mul_one]
            calc ENNReal.ofReal (sk ^ (d + 1))⁻¹ *
                  (ENNReal.ofReal (1 + ηk) * (ENNReal.ofReal (sk ^ (d + 1)) * volume (s ∩ Metric.ball 0 1)))
                = (ENNReal.ofReal (sk ^ (d + 1))⁻¹ * ENNReal.ofReal (sk ^ (d + 1))) *
                    (ENNReal.ofReal (1 + ηk) * volume (s ∩ Metric.ball 0 1)) := by ring
              _ = ENNReal.ofReal (1 + ηk) * volume (s ∩ Metric.ball 0 1) := by
                  rw [hcancel, one_mul]
    -- Construct smooth `h` solving `det D² h = 1` on `ball 0 1` within `C_comp * ηk` of `vk`.
    obtain ⟨h, hh_cd, hh_conv, hh_pd, hh_det, hh_close_raw⟩ :=
      PaperLib.MongeAmpere.exists_smooth_const_det_approx (m := d) (L := 2) (c := 1) (c_hi := 1)
        (R := 1) (r := ηk) (K_ratio := 1) (by norm_num) one_pos le_rfl hηk_pos
        (hηk_le_half.trans (by norm_num)) zero_le_one (by linarith) hvk_conv hvk_cont hvk_bnd
        hMA_low hMA_high
    have hh_close : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        |h z - vk z| ≤ C_comp * ηk := hh_close_raw
    have hh_cd2 : ContDiffOn ℝ 2 h (Metric.ball 0 1) := hh_cd.of_le (by simp)
    have hh_quad_close : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        |h z - (1 / 2 : ℝ) * ‖z‖ ^ 2| ≤ 2 * δk := fun z hz => by
      have h1 := hh_close z hz
      have h2 := hvk_close z (Metric.ball_subset_closedBall hz)
      have htri := abs_add_le (h z - vk z) (vk z - (1 / 2 : ℝ) * ‖z‖ ^ 2)
      rw [sub_add_sub_cancel] at htri
      linarith
    have h2δk_le_pog : 2 * δk ≤ δ_pog := by
      have h1 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      nlinarith
    obtain ⟨hh_hess_up, hA_close, hh_tay⟩ :=
      hSchTay (by positivity) h2δk_le_pog hh_cd hh_conv hh_pd hh_det hh_quad_close
    -- Bound `|h 0|` and `‖∇ h 0‖`.
    have hh0_abs : |h 0| ≤ C_comp * ηk := by
      simpa [hvk0] using hh_close 0 (mem_ball_self one_pos)
    have hgrad_h0 : ‖∇ h 0‖ ≤ δk * s_star / 16 := by
      by_cases hg0 : ∇ h 0 = 0
      · rw [hg0, norm_zero]; positivity
      · have hgn : 0 < ‖∇ h 0‖ := norm_pos_iff.mpr hg0
        set t : ℝ := Real.sqrt (4 * C_comp * ηk / Lam₂)
        have ht_pos : 0 < t := Real.sqrt_pos.mpr (by positivity)
        have ht_sq : t ^ 2 = 4 * C_comp * ηk / Lam₂ := Real.sq_sqrt (by positivity)
        have h4LC_le : 4 * Lam₂ * C_comp * ηk ≤ (δk * s_star / 16) ^ 2 := by
          have h1 : η_0 ≤ (δ_star * s_star) ^ 2 / (1024 * Lam₂ * C_comp) :=
            (min_le_right _ _).trans (min_le_right _ _)
          have h2 : 4 * Lam₂ * C_comp * η_0 ≤ (δ_star * s_star / 16) ^ 2 := by
            have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 4 * Lam₂ * C_comp)
            have heq : 4 * Lam₂ * C_comp * ((δ_star * s_star) ^ 2 / (1024 * Lam₂ * C_comp)) =
                (δ_star * s_star / 16) ^ 2 := by field_simp [hC_comp_pos.ne']; ring
            linarith
          calc 4 * Lam₂ * C_comp * ηk
              = (4 * Lam₂ * C_comp * η_0) * (1 / 4 : ℝ) ^ k := by dsimp only [ηk]; ring
            _ ≤ (δ_star * s_star / 16) ^ 2 * ((1 / 2 : ℝ) ^ k) ^ 2 := by
                have hsq14 : (1 / 4 : ℝ) ^ k = ((1 / 2 : ℝ) ^ k) ^ 2 := by
                  rw [← pow_mul, mul_comm, pow_mul]; norm_num
                rw [hsq14]
                exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
            _ = (δk * s_star / 16) ^ 2 := by dsimp only [δk]; ring
        have ht_lt_ρ₀ : t < ρ₀ := by
          have hsq : t ^ 2 < ρ₀ ^ 2 := by
            rw [ht_sq]
            have h1 : 4 * C_comp * ηk / Lam₂ ≤ (δk * s_star / 16) ^ 2 / Lam₂ ^ 2 := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith [h4LC_le]
            have h2 : (δk * s_star / 16) ^ 2 / Lam₂ ^ 2 ≤ (δk * s_star / 16) ^ 2 :=
              div_le_self (sq_nonneg _) (by nlinarith)
            have h3 : δk * s_star / 16 < ρ₀ := by
              have hhalf : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
              have : δk ≤ 1 / 32 := by nlinarith
              nlinarith
            have hnn : 0 ≤ δk * s_star / 16 := by positivity
            nlinarith [h1, h2, h3, hnn]
          nlinarith
        set w : EuclideanSpace ℝ (Fin (d + 1)) := (-(t / ‖∇ h 0‖)) • ∇ h 0
        have hw_norm : ‖w‖ = t := by
          dsimp only [w]
          rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity),
            div_mul_cancel₀ _ hgn.ne']
        have hw_ball : w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) ρ₀ := by
          rw [mem_ball_zero_iff, hw_norm]; exact ht_lt_ρ₀
        -- Second-order upper bound `h w ≤ h 0 + ⟪∇ h 0, w⟫ + (Lam₂ / 2) * ‖w‖²` along `[0, w]`.
        have hh_up : h w ≤ h 0 + ⟪∇ h 0, w⟫ + (Lam₂ / 2) * t ^ 2 := by
          let φ : ℝ → ℝ := fun τ =>
            (Lam₂ / 2) * τ ^ 2 * t ^ 2 - (h (τ • w) - h 0 - τ * ⟪∇ h 0, w⟫)
          have hseg : ∀ τ ∈ Icc (0 : ℝ) 1, τ • w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) ρ₀ :=
            fun τ hτ => by
              rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hτ.1, hw_norm]
              exact (mul_le_of_le_one_left ht_pos.le hτ.2).trans_lt ht_lt_ρ₀
          have hseg1 : ∀ τ ∈ Icc (0 : ℝ) 1, τ • w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 :=
            fun τ hτ => Metric.ball_subset_ball (hρ₀_le.trans (by norm_num)) (hseg τ hτ)
          have hφ_d1 : ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivAt φ
              (Lam₂ * τ * t ^ 2 - (⟪∇ h (τ • w), w⟫ - ⟪∇ h 0, w⟫)) τ := fun τ hτ => by
            have hline : HasDerivAt (fun s : ℝ => s • w) w τ := by
              simpa using (hasDerivAt_id τ).smul_const w
            have hh_at := ((hh_cd.contDiffAt (isOpen_ball.mem_nhds (hseg1 τ hτ))).differentiableAt
              (by simp)).hasGradientAt.hasFDerivAt.comp_hasDerivAt τ hline
            rw [toDual_apply_apply] at hh_at
            have h1 : HasDerivAt (fun s : ℝ => (Lam₂ / 2) * s ^ 2 * t ^ 2) (Lam₂ * τ * t ^ 2) τ :=
              (((hasDerivAt_pow 2 τ).const_mul (Lam₂ / 2)).mul_const (t ^ 2)).congr_deriv (by ring)
            have h2 : HasDerivAt (fun s : ℝ => s * ⟪∇ h 0, w⟫) ⟪∇ h 0, w⟫ τ := by
              simpa using (hasDerivAt_id τ).mul_const ⟪∇ h 0, w⟫
            exact h1.sub ((hh_at.sub_const (h 0)).sub h2)
          have hφ_d1_nn : ∀ τ ∈ Icc (0 : ℝ) 1, 0 ≤ Lam₂ * τ * t ^ 2 - (⟪∇ h (τ • w), w⟫ - ⟪∇ h 0, w⟫) := by
            intro τ hτ
            let ψ : ℝ → ℝ := fun s => Lam₂ * s * t ^ 2 - (⟪∇ h (s • w), w⟫ - ⟪∇ h 0, w⟫)
            have hψ_d : ∀ s ∈ Icc (0 : ℝ) τ, HasDerivAt ψ
                (Lam₂ * t ^ 2 - ⟪fderiv ℝ (∇ h) (s • w) w, w⟫) s := fun s hs => by
              have hs1 := hseg1 s ⟨hs.1, hs.2.trans hτ.2⟩
              have hline : HasDerivAt (fun r : ℝ => r • w) w s := by
                simpa using (hasDerivAt_id s).smul_const w
              have hg_diff : DifferentiableAt ℝ (∇ h) (s • w) :=
                ((toDual ℝ (EuclideanSpace ℝ (Fin (d + 1)))).symm.contDiff.contDiffAt.comp (s • w)
                  ((hh_cd2.contDiffAt (isOpen_ball.mem_nhds hs1)).fderiv_right
                    (m := 1) (by norm_num))).differentiableAt one_ne_zero
              have hinner_d : HasDerivAt (fun r : ℝ => ⟪∇ h (r • w), w⟫)
                  ⟪fderiv ℝ (∇ h) (s • w) w, w⟫ s := by
                simpa using (hg_diff.hasFDerivAt.comp_hasDerivAt s hline).inner ℝ (hasDerivAt_const s w)
              have hlin_d : HasDerivAt (fun r : ℝ => Lam₂ * r * t ^ 2) (Lam₂ * t ^ 2) s := by
                have := ((hasDerivAt_id s).const_mul Lam₂).mul_const (t ^ 2)
                simpa using this
              exact hlin_d.sub (hinner_d.sub_const _)
            have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 τ)
              (fun s hs => (hψ_d s hs).continuousAt.continuousWithinAt)
              (fun s hs => (hψ_d s (interior_subset hs)).differentiableAt.differentiableWithinAt)
              fun s hs => by
                have hsI := interior_subset hs
                rw [(hψ_d s hsI).deriv]
                have := hh_hess_up (s • w) (hseg s ⟨hsI.1, hsI.2.trans hτ.2⟩) w
                rw [hw_norm] at this; linarith
            have h0τ := hmono (left_mem_Icc.mpr hτ.1) (right_mem_Icc.mpr hτ.1) hτ.1
            simpa [ψ] using h0τ
          have hφ_mono := monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
            (fun τ hτ => (hφ_d1 τ hτ).continuousAt.continuousWithinAt)
            (fun τ hτ => (hφ_d1 τ (interior_subset hτ)).differentiableAt.differentiableWithinAt)
            fun τ hτ => by rw [(hφ_d1 τ (interior_subset hτ)).deriv]; exact hφ_d1_nn τ (interior_subset hτ)
          have h01 := hφ_mono (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
          simp only [φ, zero_pow two_ne_zero, mul_zero, zero_mul, zero_smul, sub_self,
            one_pow, mul_one, one_smul] at h01
          linarith
        have hh_w_low : -C_comp * ηk ≤ h w := by
          have hw1 : w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 :=
            Metric.ball_subset_ball (hρ₀_le.trans (by norm_num)) hw_ball
          have hcl := (abs_le.mp (hh_close w hw1)).1
          linarith [hvk_nn w]
        have hh_0_up : h 0 ≤ C_comp * ηk := (abs_le.mp hh0_abs).2
        have hinner_w : ⟪∇ h 0, w⟫ = -(t * ‖∇ h 0‖) := by
          dsimp only [w]
          rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
          field_simp [hgn.ne']
        have hmul_le : t * ‖∇ h 0‖ ≤ 4 * C_comp * ηk := by
          rw [hinner_w, ht_sq] at hh_up
          have : (Lam₂ / 2) * (4 * C_comp * ηk / Lam₂) = 2 * C_comp * ηk := by
            field_simp [(lt_of_lt_of_le zero_lt_one hLam₂_ge1).ne']; ring
          linarith
        have hsq_gn : ‖∇ h 0‖ ^ 2 ≤ 4 * Lam₂ * C_comp * ηk := by
          have h1 : (t * ‖∇ h 0‖) ^ 2 ≤ (4 * C_comp * ηk) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hmul_le 2
          rw [mul_pow, ht_sq] at h1
          have h2 : (4 * C_comp * ηk) * ‖∇ h 0‖ ^ 2 ≤ (4 * C_comp * ηk) * (4 * Lam₂ * C_comp * ηk) := by
            have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ Lam₂)
            have hL : Lam₂ * (4 * C_comp * ηk / Lam₂ * ‖∇ h 0‖ ^ 2) = (4 * C_comp * ηk) * ‖∇ h 0‖ ^ 2 := by
              field_simp [(lt_of_lt_of_le zero_lt_one hLam₂_ge1).ne']
            have hR : Lam₂ * (4 * C_comp * ηk) ^ 2 = (4 * C_comp * ηk) * (4 * Lam₂ * C_comp * ηk) := by ring
            linarith
          exact le_of_mul_le_mul_left h2 (by positivity)
        have hsq_final : ‖∇ h 0‖ ^ 2 ≤ (δk * s_star / 16) ^ 2 := hsq_gn.trans h4LC_le
        have hnn_rhs : 0 ≤ δk * s_star / 16 := by positivity
        nlinarith [norm_nonneg (∇ h 0), hnn_rhs]
    -- Build `M = (fderiv ℝ (∇ h) 0)⁻¹/²` via `exists_invSqrt_of_symm_posDef`.
    let A : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) := fderiv ℝ (∇ h) 0
    have hA_symm : ∀ u w : EuclideanSpace ℝ (Fin (d + 1)), ⟪A u, w⟫ = ⟪u, A w⟫ := by
      have hcd2 : ContDiffAt ℝ 2 h 0 := hh_cd2.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
      have hgrad1 : ContDiffAt ℝ 1 (∇ h) 0 :=
        (toDual ℝ (EuclideanSpace ℝ (Fin (d + 1)))).symm.contDiff.contDiffAt.comp 0
          (hcd2.fderiv_right (m := 1) (by norm_num))
      exact TauCeti.isSymmetric_of_hasFDerivAt_gradient
        ((hcd2.eventually (by norm_num)).mono fun y hy => hy.differentiableAt (by norm_num))
        (hgrad1.differentiableAt one_ne_zero).hasFDerivAt
    have hA_close_half : ‖A - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (d + 1)))‖ ≤ 1 / 2 := by
      have h1 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have h2 : 2 * C_hess * δk ≤ 2 * C_hess * δ_star := by
        dsimp only [δk]
        have hnn : 0 ≤ 2 * C_hess * δ_star := by positivity
        nlinarith [mul_le_mul_of_nonneg_left h1 hnn]
      have h3 : ‖A - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (d + 1)))‖ ≤ 2 * C_hess * δk := by
        linarith [hA_close]
      linarith
    have hA_quad : ∀ u : EuclideanSpace ℝ (Fin (d + 1)),
        (1 / 2 : ℝ) * ‖u‖ ^ 2 ≤ ⟪A u, u⟫ ∧ ⟪A u, u⟫ ≤ (3 / 2 : ℝ) * ‖u‖ ^ 2 := fun u => by
      let D_op : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
        A - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (d + 1)))
      have hdiff : |⟪D_op u, u⟫| ≤ (1 / 2 : ℝ) * ‖u‖ ^ 2 := by
        calc |⟪D_op u, u⟫|
            ≤ ‖D_op u‖ * ‖u‖ := abs_real_inner_le_norm _ _
          _ ≤ (‖D_op‖ * ‖u‖) * ‖u‖ :=
              mul_le_mul_of_nonneg_right (D_op.le_opNorm u) (norm_nonneg u)
          _ ≤ ((1 / 2 : ℝ) * ‖u‖) * ‖u‖ := by gcongr
          _ = (1 / 2 : ℝ) * ‖u‖ ^ 2 := by ring
      have heq : ⟪D_op u, u⟫ = ⟪A u, u⟫ - ‖u‖ ^ 2 := by
        simp [D_op, inner_sub_left]
      rw [heq, abs_le] at hdiff
      constructor <;> linarith
    obtain ⟨M, _, hAM, hdetM, _, _, hM_pert⟩ :=
      exists_invSqrt_of_symm_posDef (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 3 / 2)
        hA_symm hA_quad (hh_det 0 (mem_ball_self one_pos))
    obtain ⟨hM_close, hMi_close⟩ := hM_pert hA_close_half
    have hM_le2 : ‖M.toContinuousLinearMap‖ ≤ 2 := by
      have h1 := norm_add_le (M.toContinuousLinearMap - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (d + 1))))
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (d + 1))))
      rw [sub_add_cancel] at h1
      linarith [ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin (d + 1)))]
    have hA_close' : ‖A - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (d + 1)))‖ ≤
        2 * C_hess * (δ_star * (1 / 2 : ℝ) ^ k) := by
      dsimp only [A, δk] at hA_close ⊢; linarith
    refine ⟨M, hdetM, hM_close.trans hA_close', hMi_close.trans hA_close', fun z hz => ?_⟩
    set y : EuclideanSpace ℝ (Fin (d + 1)) := s_star • M z
    have hzn : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
    have hy_norm : ‖y‖ ≤ 2 * s_star := by
      dsimp only [y]
      rw [norm_smul, Real.norm_of_nonneg hs_pos.le]
      calc s_star * ‖M z‖ ≤ s_star * (2 * ‖z‖) :=
            mul_le_mul_of_nonneg_left ((M.toContinuousLinearMap.le_opNorm z).trans
              (mul_le_mul_of_nonneg_right hM_le2 (norm_nonneg z))) hs_pos.le
        _ ≤ s_star * 2 := mul_le_mul_of_nonneg_left (by linarith) hs_pos.le
        _ = 2 * s_star := by ring
    have hy_ρ : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) (ρ₀ / 2) := by
      rw [mem_closedBall_zero_iff]; linarith [hs_le_ρ]
    have hy_1 : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 :=
      Metric.closedBall_subset_ball (by linarith [hρ₀_le]) hy_ρ
    have hnext_eq : v ((s_star ^ (k + 1)) • (M.trans B) z) / (s_star ^ (k + 1)) ^ 2 =
        vk y / s_star ^ 2 := by
      dsimp only [vk, y, sk]
      rw [pow_succ, mul_pow, ← div_div]
      congr 2
      rw [ContinuousLinearEquiv.trans_apply, map_smul, smul_smul, mul_comm]
    rw [hnext_eq]
    have hquad_y : (1 / 2 : ℝ) * ⟪A y, y⟫ = (1 / 2 : ℝ) * s_star ^ 2 * ‖z‖ ^ 2 := by
      dsimp only [y]
      rw [map_smul, real_inner_smul_left, real_inner_smul_right, hAM z]; ring
    have hsplit : vk y / s_star ^ 2 - (1 / 2 : ℝ) * ‖z‖ ^ 2 =
        ((vk y - h y) + (h y - (h 0 + ⟪∇ h 0, y⟫ + (1 / 2 : ℝ) * ⟪A y, y⟫)) +
          h 0 + ⟪∇ h 0, y⟫) / s_star ^ 2 := by
      rw [hquad_y]; field_simp [hs_pos.ne']; ring
    rw [hsplit, abs_div, abs_of_pos (sq_pos_of_pos hs_pos), div_le_iff₀ (sq_pos_of_pos hs_pos)]
    have ht1 : |vk y - h y| ≤ δk * s_star ^ 2 / 16 := by
      rw [abs_sub_comm]; exact (hh_close y hy_1).trans hCη_le
    have ht2 : |h 0| ≤ δk * s_star ^ 2 / 16 := hh0_abs.trans hCη_le
    have ht3 : |⟪∇ h 0, y⟫| ≤ δk * s_star ^ 2 / 8 := by
      calc |⟪∇ h 0, y⟫| ≤ ‖∇ h 0‖ * ‖y‖ := abs_real_inner_le_norm _ _
        _ ≤ (δk * s_star / 16) * (2 * s_star) :=
            mul_le_mul hgrad_h0 hy_norm (norm_nonneg y) (by positivity)
        _ = δk * s_star ^ 2 / 8 := by ring
    have ht4 : |h y - (h 0 + ⟪∇ h 0, y⟫ + (1 / 2 : ℝ) * ⟪A y, y⟫)| ≤ δk * s_star ^ 2 / 4 := by
      have h1 := hh_tay y hy_ρ
      have hpow : ‖y‖ ^ (5 / 2 : ℝ) ≤ (2 * s_star) ^ (5 / 2 : ℝ) :=
        Real.rpow_le_rpow (norm_nonneg y) hy_norm (by norm_num)
      have h25 : (2 * s_star) ^ (5 / 2 : ℝ) = (4 * Real.sqrt 2 * Real.sqrt s_star) * s_star ^ 2 := by
        rw [Real.mul_rpow (by norm_num) hs_pos.le]
        have h2a : (2 : ℝ) ^ (5 / 2 : ℝ) = 4 * Real.sqrt 2 := by
          rw [show (5 / 2 : ℝ) = 2 + 1 / 2 by norm_num, Real.rpow_add two_pos,
            Real.rpow_two, ← Real.sqrt_eq_rpow]; norm_num
        have h2b : s_star ^ (5 / 2 : ℝ) = s_star ^ 2 * Real.sqrt s_star := by
          rw [show (5 / 2 : ℝ) = 2 + 1 / 2 by norm_num, Real.rpow_add hs_pos,
            Real.rpow_two, ← Real.sqrt_eq_rpow]
        rw [h2a, h2b]; ring
      have hsqrt2 : Real.sqrt 2 ≤ 2 := by
        have := Real.sqrt_le_sqrt (show (2 : ℝ) ≤ 2 ^ 2 by norm_num)
        rwa [Real.sqrt_sq (by norm_num)] at this
      calc |h y - (h 0 + ⟪∇ h 0, y⟫ + (1 / 2 : ℝ) * ⟪A y, y⟫)|
          ≤ C_sch * (2 * δk) * ‖y‖ ^ (5 / 2 : ℝ) := h1
        _ ≤ C_sch * (2 * δk) * ((4 * Real.sqrt 2 * Real.sqrt s_star) * s_star ^ 2) := by
            rw [← h25]; exact mul_le_mul_of_nonneg_left hpow (by positivity)
        _ ≤ C_sch * (2 * δk) * ((4 * 2 * Real.sqrt s_star) * s_star ^ 2) := by
            gcongr
        _ = (16 * C_sch * Real.sqrt s_star) * (δk * s_star ^ 2) := by ring
        _ ≤ (1 / 4 : ℝ) * (δk * s_star ^ 2) :=
            mul_le_mul_of_nonneg_right hs_sch (by positivity)
        _ = δk * s_star ^ 2 / 4 := by ring
    have htri1 := abs_add_le ((vk y - h y) + (h y - (h 0 + ⟪∇ h 0, y⟫ + (1 / 2 : ℝ) * ⟪A y, y⟫)) + h 0) ⟪∇ h 0, y⟫
    have htri2 := abs_add_le ((vk y - h y) + (h y - (h 0 + ⟪∇ h 0, y⟫ + (1 / 2 : ℝ) * ⟪A y, y⟫))) (h 0)
    have htri3 := abs_add_le (vk y - h y) (h y - (h 0 + ⟪∇ h 0, y⟫ + (1 / 2 : ℝ) * ⟪A y, y⟫))
    have hδk1 : δ_star * (1 / 2 : ℝ) ^ (k + 1) * s_star ^ 2 = (1 / 2 : ℝ) * δk * s_star ^ 2 := by
      dsimp only [δk]; rw [pow_succ]; ring
    linarith
  -- Construct the sequence `(B_k)` inductively maintaining `‖B_k‖, ‖B_k⁻¹‖ ≤ 2 - (1/2)^k`!
  have hseq : ∀ k : ℕ, ∃ B : EuclideanSpace ℝ (Fin (d + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (d + 1)),
      LinearMap.det (B.toLinearEquiv : EuclideanSpace ℝ (Fin (d + 1)) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin (d + 1))) = 1 ∧
      ‖(B : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1)))‖ ≤
        2 - (1 / 2 : ℝ) ^ k ∧
      ‖(B.symm : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1)))‖ ≤
        2 - (1 / 2 : ℝ) ^ k ∧
      ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        |v ((s_star ^ k) • B z) / (s_star ^ k) ^ 2 - (1 / 2 : ℝ) * ‖z‖ ^ 2| ≤
          δ_star * (1 / 2 : ℝ) ^ k := by
    intro k
    induction k with
    | zero =>
      refine ⟨ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin (d + 1))),
        by change LinearMap.det (LinearMap.id : EuclideanSpace ℝ (Fin (d + 1)) →ₗ[ℝ]
          EuclideanSpace ℝ (Fin (d + 1))) = 1; exact LinearMap.det_id, ?_, ?_, fun z hz => ?_⟩
      · simp only [pow_zero, ContinuousLinearEquiv.coe_refl]
        linarith [ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin (d + 1)))]
      · simp only [pow_zero, ContinuousLinearEquiv.refl_symm, ContinuousLinearEquiv.coe_refl]
        linarith [ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin (d + 1)))]
      · simpa using hv_init z hz
    | succ k ih =>
      obtain ⟨B, hdetB, hB_le, hBi_le, hvk_close⟩ := ih
      have hB_le2 : ‖B.toContinuousLinearMap‖ ≤ 2 := by
        linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k]
      have hBi_le2 : ‖B.symm.toContinuousLinearMap‖ ≤ 2 := by
        linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k]
      have hskB_le : (s_star ^ k) * ‖B.toContinuousLinearMap‖ ≤ 1 := by
        cases k with
        | zero => simp only [pow_zero, one_mul] at hB_le ⊢; linarith
        | succ k' =>
          have h1 : s_star ^ (k' + 1) ≤ 1 / 4 := by
            rw [pow_succ]
            have hle1 : s_star ^ k' ≤ 1 := pow_le_one₀ hs_pos.le (hs_le_q.trans (by norm_num))
            exact (mul_le_mul_of_nonneg_right hle1 hs_pos.le).trans (by rw [one_mul]; exact hs_le_q)
          calc s_star ^ (k' + 1) * ‖B.toContinuousLinearMap‖
              ≤ (1 / 4 : ℝ) * 2 := mul_le_mul h1 hB_le2 (norm_nonneg _) (by norm_num)
            _ ≤ 1 := by norm_num
      obtain ⟨M, hdetM, hM_close, hMi_close, hnext⟩ :=
        hstep k B hdetB hB_le2 hBi_le2 hskB_le hvk_close
      have hM_norm : ‖M.toContinuousLinearMap‖ ≤ 1 + (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ k := by
        have htri := norm_add_le
          (M.toContinuousLinearMap - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (d + 1))))
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (d + 1))))
        rw [sub_add_cancel] at htri
        have h1 : 2 * C_hess * (δ_star * (1 / 2 : ℝ) ^ k) ≤ (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ k := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (by norm_num) k)
        linarith [ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin (d + 1)))]
      have hMi_norm : ‖M.symm.toContinuousLinearMap‖ ≤ 1 + (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ k := by
        have htri := norm_add_le
          (M.symm.toContinuousLinearMap - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (d + 1))))
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (d + 1))))
        rw [sub_add_cancel] at htri
        have h1 : 2 * C_hess * (δ_star * (1 / 2 : ℝ) ^ k) ≤ (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ k := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (by norm_num) k)
        linarith [ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin (d + 1)))]
      have hprod_step : (2 - (1 / 2 : ℝ) ^ k) * (1 + (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ k) ≤
          2 - (1 / 2 : ℝ) ^ (k + 1) := by
        have hnn : 0 ≤ ((1 / 2 : ℝ) ^ k) ^ 2 := sq_nonneg _
        have hring : (2 - (1 / 2 : ℝ) ^ k) * (1 + (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ k) =
            2 - (1 / 2 : ℝ) ^ (k + 1) - (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k - (1 / 8 : ℝ) * ((1 / 2 : ℝ) ^ k) ^ 2 := by
          rw [pow_succ]; ring
        rw [hring]
        linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k]
      refine ⟨M.trans B, ?_, ?_, ?_, hnext⟩
      · change LinearMap.det (B.toLinearEquiv.toLinearMap.comp M.toLinearEquiv.toLinearMap) = 1
        rw [LinearMap.det_comp, hdetB, hdetM, mul_one]
      · have hcomp : (M.trans B).toContinuousLinearMap =
            B.toContinuousLinearMap.comp M.toContinuousLinearMap := by
          ext x; simp
        rw [hcomp]
        calc ‖B.toContinuousLinearMap.comp M.toContinuousLinearMap‖
            ≤ ‖B.toContinuousLinearMap‖ * ‖M.toContinuousLinearMap‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ (2 - (1 / 2 : ℝ) ^ k) * (1 + (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ k) :=
              mul_le_mul hB_le hM_norm (norm_nonneg _)
                (by linarith [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) (n := k)])
          _ ≤ 2 - (1 / 2 : ℝ) ^ (k + 1) := hprod_step
      · have hsym : (M.trans B).symm.toContinuousLinearMap =
            M.symm.toContinuousLinearMap.comp B.symm.toContinuousLinearMap := by
          ext x; simp
        rw [hsym]
        calc ‖M.symm.toContinuousLinearMap.comp B.symm.toContinuousLinearMap‖
            ≤ ‖M.symm.toContinuousLinearMap‖ * ‖B.symm.toContinuousLinearMap‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ (1 + (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ k) * (2 - (1 / 2 : ℝ) ^ k) :=
              mul_le_mul hMi_norm hBi_le (norm_nonneg _) (by positivity)
          _ ≤ 2 - (1 / 2 : ℝ) ^ (k + 1) := by linarith
  -- Extract the quadratic upper bound `v y ≤ C_q * ‖y‖²` for every `y ∈ closedBall 0 (s_star / 2)`.
  intro y hy
  by_cases hy0 : y = 0
  · subst hy0; simp [hv0]
  · have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    have hy_le : ‖y‖ ≤ s_star / 2 := mem_closedBall_zero_iff.mp hy
    have htend0 : Tendsto (fun k : ℕ => s_star ^ k / 2) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hs_pos.le (hs_le_q.trans_lt (by norm_num))).div_const 2
    have hex : ∃ N : ℕ, s_star ^ N / 2 < ‖y‖ := (htend0.eventually (gt_mem_nhds hyn)).exists
    let N := Nat.find hex
    have hN_lt : s_star ^ N / 2 < ‖y‖ := Nat.find_spec hex
    have hN_pos : 0 < N := by
      by_contra h0
      have hN0 : N = 0 := Nat.eq_zero_of_not_pos h0
      rw [hN0, pow_zero] at hN_lt; linarith
    set k : ℕ := N - 1
    have hle_k : ‖y‖ ≤ s_star ^ k / 2 := not_lt.1 (Nat.find_min hex (Nat.sub_lt hN_pos one_pos))
    have hgt_k1 : s_star ^ (k + 1) / 2 < ‖y‖ := by rwa [show k + 1 = N from Nat.sub_add_cancel hN_pos]
    obtain ⟨B, _, _, hBi_le, hvk_close⟩ := hseq k
    have hBi_le2 : ‖B.symm.toContinuousLinearMap‖ ≤ 2 := by
      linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k]
    set z : EuclideanSpace ℝ (Fin (d + 1)) := (s_star ^ k)⁻¹ • B.symm y
    have hz_ball : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 := by
      rw [mem_closedBall_zero_iff]
      dsimp only [z]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg hs_pos.le k))]
      calc (s_star ^ k)⁻¹ * ‖B.symm y‖
          ≤ (s_star ^ k)⁻¹ * (2 * ‖y‖) :=
            mul_le_mul_of_nonneg_left ((B.symm.toContinuousLinearMap.le_opNorm y).trans
              (mul_le_mul_of_nonneg_right hBi_le2 (norm_nonneg y)))
              (inv_nonneg.mpr (pow_nonneg hs_pos.le k))
        _ ≤ (s_star ^ k)⁻¹ * (2 * (s_star ^ k / 2)) := by
            exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr (pow_nonneg hs_pos.le k))
        _ = 1 := by field_simp [(pow_pos hs_pos k).ne']
    have hBy : (s_star ^ k) • B z = y := by
      dsimp only [z]
      rw [map_smul, smul_smul, mul_inv_cancel₀ (pow_pos hs_pos k).ne', one_smul,
        ContinuousLinearEquiv.apply_symm_apply]
    have hcl := (abs_le.mp (hvk_close z hz_ball)).2
    rw [hBy] at hcl
    have hzn : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz_ball
    have hhalf : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hvy_le : v y / (s_star ^ k) ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
    have hvy_le2 : v y ≤ (s_star ^ k) ^ 2 := by
      simpa using (div_le_iff₀ (sq_pos_of_pos (pow_pos hs_pos k))).mp hvy_le
    have hsk_le_y : s_star ^ k ≤ 2 / s_star * ‖y‖ := by
      rw [pow_succ] at hgt_k1
      have : s_star ^ k * s_star < 2 * ‖y‖ := by linarith
      rw [div_mul_eq_mul_div, le_div_iff₀ hs_pos]; linarith
    have hsk_sq : (s_star ^ k) ^ 2 ≤ (2 / s_star * ‖y‖) ^ 2 :=
      pow_le_pow_left₀ (pow_nonneg hs_pos.le k) hsk_le_y 2
    have hC_eq : (2 / s_star * ‖y‖) ^ 2 = C_q * ‖y‖ ^ 2 := by dsimp only [C_q]; ring
    linarith

end UnitBallIteration

end

end CurvatureImageIterations
