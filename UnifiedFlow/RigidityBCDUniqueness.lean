/-
Adapted from M. N. Ivaki's Lean formalization of Iterations of curvature images,
PDE/BCDUniqueness.lean.
https://github.com/mohammadivaki/curvature-image-iterations/tree/227beb432bfb0c299e064e6afa2874f45d234097/CurvatureImageIterations
-/
module

public import UnifiedFlow.RigidityBCDFormula

/-! # Rigidity of the shrinking soliton

For α ≤ 1/2 we apply the strong maximum principle to Z. For α > 1/2
we first prove that a maximum of W is umbilic and then apply the local
strong maximum principle to Z. -/

@[expose] public section
noncomputable section

open scoped RealInnerProductSpace Pointwise Topology NNReal ContDiff Gradient Matrix Classical
open Set Metric Filter InnerProductSpace

namespace UnifiedFlow.Rigidity.BCD

set_option maxSynthPendingDepth 3

private lemma hasDerivAt_finset_sum' {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {f' : ι → ℝ} {t : ℝ} (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) t) :
    HasDerivAt (fun x => ∑ i ∈ s, f i x) (∑ i ∈ s, f' i) t := by
  have heq : (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, f i := by ext x; simp [Finset.sum_apply]
  rw [heq]; exact HasDerivAt.sum hf

private lemma hasFDerivAt_norm_ne_zero {d : ℕ} {z : E d} (hz : z ≠ 0) :
    HasFDerivAt (fun w : E d => ‖w‖) (‖z‖⁻¹ • innerSL ℝ z) z := by
  let sqn : E d → ℝ := fun w => ‖w‖ ^ 2
  have hsq : HasFDerivAt sqn ((2 : ℝ) • innerSL ℝ z) z := by
    have h1 := (hasFDerivAt_id z).inner ℝ (hasFDerivAt_id z)
    have hfun : (fun t : E d => ⟪id t, id t⟫) = sqn := funext fun w => real_inner_self_eq_norm_sq w
    rw [hfun] at h1
    refine h1.congr_fderiv ?_; ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, fderivInnerCLM_apply, clm_smul_apply, innerSL_apply_apply,
      smul_eq_mul, id_eq]
    rw [real_inner_comm]; ring
  have hpos : 0 < sqn z := sq_pos_of_pos (norm_pos_iff.mpr hz)
  have hsqrt := (Real.hasDerivAt_sqrt hpos.ne').comp_hasFDerivAt z hsq
  have heq : Real.sqrt ∘ sqn = fun w : E d => ‖w‖ := funext fun w => Real.sqrt_sq (norm_nonneg w)
  rw [heq] at hsqrt
  refine hsqrt.congr_fderiv ?_; ext v
  simp only [clm_smul_apply, innerSL_apply_apply, smul_eq_mul]
  have hs : Real.sqrt (sqn z) = ‖z‖ := Real.sqrt_sq (norm_nonneg z)
  rw [hs]
  field_simp [(norm_pos_iff.mpr hz).ne']

private lemma eq_unitBall_of_eq_smul_unitBall {m : ℕ} {α : ℝ} (hα_pos : 0 < α)
    {L : ConvexBody (E (m + 1))}
    (hK_eq : ∀ u : Sphere (m + 1), L.gaussCurvature u = (L.innerSupportFun u.1) ^ α⁻¹)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hL_ball : L = r₀ • unitBall (m + 1)) :
    L = unitBall (m + 1) := by
  have hr₀_one : r₀ = 1 := by
    let u0 : Sphere (m + 1) := ⟨northPoleVec m, by simp [northPoleVec]⟩
    have hK := hK_eq u0
    have hsupp_eq : L.innerSupportFun = fun z => r₀ * ‖z‖ := funext fun z => by
      rw [← supportFn_eq_innerSupportFun, hL_ball, supportFn_smul_body _ hr₀.le, supportFn_unitBall]
    have hgrad_norm : ∀ z : E (m + 1), z ≠ 0 → ∇ (fun w : E (m + 1) => r₀ * ‖w‖) z = (r₀ / ‖z‖) • z := fun z hz => by
      have hd := (hasFDerivAt_norm_ne_zero hz).const_mul r₀
      have hgr : HasGradientAt (fun w : E (m + 1) => r₀ * ‖w‖) ((r₀ / ‖z‖) • z) z := by
        rw [hasGradientAt_iff_hasFDerivAt]
        refine hd.congr_fderiv ?_; ext v
        simp only [toDual_apply_apply, clm_smul_apply, innerSL_apply_apply, smul_eq_mul,
          real_inner_smul_left, div_eq_mul_inv]; ring
      exact hgr.gradient
    have htang_eq : ConvexBody.tangentialHessian L.innerSupportFun u0.1 = r₀ • LinearMap.id := by
      have hu0_ne : u0.1 ≠ 0 := norm_pos_iff.mp (by rw [mem_sphere_zero_iff_norm.mp u0.2]; exact one_pos)
      have hu0_norm : ‖u0.1‖ = 1 := mem_sphere_zero_iff_norm.mp u0.2
      have hfd_gr : fderiv ℝ (∇ L.innerSupportFun) u0.1 =
          r₀ • (ContinuousLinearMap.id ℝ (E (m + 1)) -
            (ContinuousLinearMap.smulRight (innerSL ℝ u0.1) u0.1)) := by
        have hev : ∇ L.innerSupportFun =ᶠ[𝓝 u0.1] fun z => (r₀ * ‖z‖⁻¹) • z := by
          filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hu0_ne] with z hz
          rw [hsupp_eq, hgrad_norm z hz, div_eq_mul_inv]
        rw [hev.fderiv_eq]
        let nrm : E (m + 1) → ℝ := fun z => ‖z‖
        have hnrm_ne : nrm u0.1 ≠ 0 := by dsimp only [nrm]; rw [hu0_norm]; exact one_ne_zero
        have hinv_d : HasFDerivAt (fun z : E (m + 1) => r₀ * ‖z‖⁻¹)
            ((-r₀) • innerSL ℝ u0.1) u0.1 := by
          have h1 := ((hasDerivAt_inv hnrm_ne).comp_hasFDerivAt u0.1
            (hasFDerivAt_norm_ne_zero hu0_ne)).const_mul r₀
          refine h1.congr_fderiv ?_; ext v
          simp only [clm_smul_apply, innerSL_apply_apply, smul_eq_mul, nrm, hu0_norm]; ring
        have htot_eq : fderiv ℝ (fun z : E (m + 1) => (r₀ * ‖z‖⁻¹) • z) u0.1 =
            (r₀ * ‖u0.1‖⁻¹) • ContinuousLinearMap.id ℝ (E (m + 1)) +
              ((-r₀) • innerSL ℝ u0.1).smulRight u0.1 :=
          (hinv_d.smul (hasFDerivAt_id u0.1)).fderiv
        rw [htot_eq]; refine ContinuousLinearMap.ext fun v => ?_
        rw [clm_add_apply, clm_smul_apply, clm_smul_apply, clm_sub_apply,
          ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smulRight_apply,
          clm_smul_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply, hu0_norm]
        ext i
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, inv_one, mul_one]
        ring
      refine LinearMap.ext fun v => ?_
      apply ext_inner_right ℝ; intro w
      rw [ConvexBody.inner_tangentialHessian_eq L.innerSupportFun u0.1 v w, hfd_gr]
      have hv_orth : ⟪u0.1, v.1⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.2
      rw [clm_smul_apply, clm_sub_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, hv_orth, zero_smul, sub_zero,
        LinearMap.smul_apply, LinearMap.id_apply, real_inner_smul_left]
      change r₀ * ⟪v.1, w.1⟫ = ⟪(r₀ • v).1, w.1⟫
      simp [real_inner_smul_left]
    have hfin : Module.finrank ℝ (ℝ ∙ u0.1)ᗮ = m := by
      have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ u0.1)
      have h2 : Module.finrank ℝ (ℝ ∙ u0.1) = 1 :=
        finrank_span_singleton (norm_pos_iff.mp (by rw [mem_sphere_zero_iff_norm.mp u0.2]; exact one_pos))
      rw [finrank_euclideanSpace_fin, h2] at h1; omega
    have hdet_eq : LinearMap.det (ConvexBody.tangentialHessian L.innerSupportFun u0.1) = r₀ ^ m := by
      rw [htang_eq, LinearMap.det_smul, hfin, LinearMap.det_id, mul_one]
    have hhu0 : L.innerSupportFun u0.1 = r₀ := by
      rw [hsupp_eq]; dsimp only; rw [mem_sphere_zero_iff_norm.mp u0.2, mul_one]
    rw [ConvexBody.gaussCurvature_def, hdet_eq, hhu0] at hK
    have hpow : r₀ ^ ((m : ℝ) + α⁻¹) = 1 := by
      have h1 : (r₀ ^ m)⁻¹ = r₀ ^ (-(m : ℝ)) := by
        rw [Real.rpow_neg hr₀.le, Real.rpow_natCast]
      rw [h1] at hK
      calc r₀ ^ ((m : ℝ) + α⁻¹) = r₀ ^ (m : ℝ) * r₀ ^ α⁻¹ := Real.rpow_add hr₀ _ _
        _ = r₀ ^ (m : ℝ) * r₀ ^ (-(m : ℝ)) := by rw [← hK]
        _ = r₀ ^ ((m : ℝ) + -(m : ℝ)) := (Real.rpow_add hr₀ _ _).symm
        _ = 1 := by rw [add_neg_cancel, Real.rpow_zero]
    have hexp_pos : (0 : ℝ) < (m : ℝ) + α⁻¹ := by positivity
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := Real.rpow_lt_rpow hr₀.le hlt hexp_pos; rw [Real.one_rpow] at this; linarith
    · have := Real.rpow_lt_rpow zero_le_one hgt hexp_pos; rw [Real.one_rpow] at this; linarith
  rw [hL_ball, hr₀_one, one_smul]

/-! ### Section 1: Low-Exponent Case `1 / (m + 2) < α ≤ 1 / 2` (`2 ≤ m`) -/

section LowAlpha

/-- **BCD Lemma 3.1** (Brendle–Choi–Daskalopoulos 2017): for `2 ≤ m`, `1 / (m + 2) < α ≤ 1 / 2`,
positive radii `r : Fin m → ℝ`, index `k : Fin m`, and arbitrary `σ : Fin m → ℝ`, the quadratic
quantity `Q` is nonnegative, and `Q = 0` forces `∑ i, σ i = 0`. -/
private lemma bcd_lemma_3_1 {m : ℕ} (hm : 2 ≤ m) {α : ℝ}
    (hα_lo : 1 / ((m : ℝ) + 2) < α) (hα_hi : α ≤ 1 / 2)
    {r : Fin m → ℝ} (hr : ∀ i, 0 < r i) (k : Fin m) (σ : Fin m → ℝ) :
    let T : ℝ := ∑ i : Fin m, r i
    let S : ℝ := ∑ i : Fin m, σ i
    let Q : ℝ :=
      ∑ i : Fin m, (σ i) ^ 2 +
      2 * ∑ i ∈ Finset.univ.erase k, (r k)⁻¹ * r i * (σ i) ^ 2 -
      4 * α * (r k)⁻¹ * (∑ i : Fin m, r i * σ i + (((m : ℝ) * α - 1) * r k - α * T) * S) * S -
      2 * α ^ 2 * (r k)⁻¹ * T * S ^ 2 +
      (2 * (m : ℝ) * α ^ 2 + ((m : ℝ) - 1) * α - 1) * S ^ 2
    0 ≤ Q ∧ (Q = 0 → S = 0) := by
  intro T S Q
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ m := Nat.ofNat_le_cast.mpr hm; linarith
  have hα_pos : 0 < α := lt_trans (by positivity) hα_lo
  have hma2 : 1 < ((m : ℝ) + 2) * α := by
    have hpos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    rwa [div_lt_iff₀ hpos, mul_comm] at hα_lo
  by_cases hS : S = 0
  · have hQ_eq : Q = ∑ i : Fin m, (σ i) ^ 2 +
        2 * ∑ i ∈ Finset.univ.erase k, (r k)⁻¹ * r i * (σ i) ^ 2 := by
      dsimp only [Q]; rw [hS]; ring
    have hnn : 0 ≤ Q := by
      rw [hQ_eq]
      refine add_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) ?_
      refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => ?_)
      exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (hr k).le) (hr i).le) (sq_nonneg _)
    exact ⟨hnn, fun _ => hS⟩
  · -- Rescale `s i = σ i / S` so `∑ i, s i = 1`, and set `τ i`.
    let s : Fin m → ℝ := fun i => σ i / S
    have hs_sum : ∑ i : Fin m, s i = 1 := by
      dsimp only [s]; rw [← Finset.sum_div, div_self hS]
    let τ : Fin m → ℝ := fun i => if i = k then s k - 1 + ((m : ℝ) - 1) * α else s i - α
    have hcard_erase : ((Finset.univ.erase k).card : ℝ) = (m : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin,
        Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    have hτ_sum : ∑ i : Fin m, τ i = 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      have h1 : ∑ i ∈ Finset.univ.erase k, τ i = (∑ i ∈ Finset.univ.erase k, s i) - ((m : ℝ) - 1) * α := by
        have heq : ∀ i ∈ Finset.univ.erase k, τ i = s i - α := fun i hi => by
          simp [τ, Finset.ne_of_mem_erase hi]
        rw [Finset.sum_congr rfl heq, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard_erase]
      have h2 : s k + ∑ i ∈ Finset.univ.erase k, s i = 1 := by
        rw [Finset.add_sum_erase _ _ (Finset.mem_univ k)]; exact hs_sum
      simp only [τ, ↓reduceIte, h1]; linarith
    have hτ_erase_sum : ∑ i ∈ Finset.univ.erase k, τ i = -τ k := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at hτ_sum; linarith
    -- Key sum-of-squares identity for `Q / S^2` (BCD lines 210–231).
    have hQ_id : Q / S ^ 2 =
        (m : ℝ) / ((m : ℝ) - 1) * (τ k + ((m : ℝ) - 1) / (m : ℝ) * (1 - ((m : ℝ) + 2) * α)) ^ 2 +
        ∑ i ∈ Finset.univ.erase k, (τ i + ((m : ℝ) - 1)⁻¹ * τ k) ^ 2 +
        2 * ∑ i ∈ Finset.univ.erase k, (r k)⁻¹ * r i * (τ i) ^ 2 +
        ((m : ℝ) - 1) / (m : ℝ) * (1 - 2 * α) * (((m : ℝ) + 2) * α - 1) := by
      have h1 : ∑ i : Fin m, (σ i) ^ 2 / S ^ 2 = ∑ i : Fin m, (s i) ^ 2 :=
        Finset.sum_congr rfl fun i _ => by dsimp only [s]; rw [div_pow]
      have h2 : ∑ i ∈ Finset.univ.erase k, (r k)⁻¹ * r i * (σ i) ^ 2 / S ^ 2 =
          ∑ i ∈ Finset.univ.erase k, (r k)⁻¹ * r i * (s i) ^ 2 :=
        Finset.sum_congr rfl fun i _ => by dsimp only [s]; rw [div_pow]; ring
      have h3 : (∑ i : Fin m, r i * σ i) / S = ∑ i : Fin m, r i * s i := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by dsimp only [s]; ring
      have hQ_div : Q / S ^ 2 =
          ∑ i : Fin m, (s i) ^ 2 +
          2 * ∑ i ∈ Finset.univ.erase k, (r k)⁻¹ * r i * (s i) ^ 2 -
          4 * α * (r k)⁻¹ * (∑ i : Fin m, r i * s i + ((m : ℝ) * α - 1) * r k - α * T) -
          2 * α ^ 2 * (r k)⁻¹ * T +
          (2 * (m : ℝ) * α ^ 2 + ((m : ℝ) - 1) * α - 1) := by
        dsimp only [Q]
        have hLHS : Q / S ^ 2 =
            (∑ i : Fin m, (σ i) ^ 2) / S ^ 2 +
            2 * ((∑ i ∈ Finset.univ.erase k, (r k)⁻¹ * r i * (σ i) ^ 2) / S ^ 2) -
            4 * α * (r k)⁻¹ * ((∑ i : Fin m, r i * σ i) / S + ((m : ℝ) * α - 1) * r k - α * T) -
            2 * α ^ 2 * (r k)⁻¹ * T +
            (2 * (m : ℝ) * α ^ 2 + ((m : ℝ) - 1) * α - 1) := by
          dsimp only [Q]; field_simp [hS]; ring
        rw [hLHS, Finset.sum_div, Finset.sum_div, h1, h2, h3]
      -- Express `s` in terms of `τ`: `s k = τ k + 1 - (m - 1) α` and `s i = τ i + α` for `i ≠ k`.
      have hs_k : s k = τ k + (1 - ((m : ℝ) - 1) * α) := by simp only [τ, ↓reduceIte]; ring
      have hs_i : ∀ i ∈ Finset.univ.erase k, s i = τ i + α := fun i hi => by
        simp only [τ, Finset.ne_of_mem_erase hi, ↓reduceIte]; ring
      have hT_split : T = r k + ∑ i ∈ Finset.univ.erase k, r i :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ k)).symm
      have hsum_s2 : ∑ i : Fin m, (s i) ^ 2 =
          (τ k) ^ 2 + (∑ i ∈ Finset.univ.erase k, (τ i) ^ 2) +
          2 * (1 - (m : ℝ) * α) * τ k + ((m : ℝ) - 1) * α ^ 2 + (1 - ((m : ℝ) - 1) * α) ^ 2 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), hs_k]
        have he : ∑ i ∈ Finset.univ.erase k, (s i) ^ 2 =
            (∑ i ∈ Finset.univ.erase k, (τ i) ^ 2) + 2 * α * (∑ i ∈ Finset.univ.erase k, τ i) +
            ((m : ℝ) - 1) * α ^ 2 := by
          have hsq : ∀ i ∈ Finset.univ.erase k, (s i) ^ 2 = (τ i) ^ 2 + 2 * α * τ i + α ^ 2 := fun i hi => by
            rw [hs_i i hi]; ring
          rw [Finset.sum_congr rfl hsq, Finset.sum_add_distrib, Finset.sum_add_distrib,
            ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hcard_erase]
        rw [he, hτ_erase_sum]; ring
      have hsum_r_s : ∑ i : Fin m, r i * s i + ((m : ℝ) * α - 1) * r k - α * T =
          r k * τ k + ∑ i ∈ Finset.univ.erase k, r i * τ i := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), hs_k, hT_split]
        have he : ∑ i ∈ Finset.univ.erase k, r i * s i =
            (∑ i ∈ Finset.univ.erase k, r i * τ i) + α * ∑ i ∈ Finset.univ.erase k, r i := by
          have h1 : ∀ i ∈ Finset.univ.erase k, r i * s i = r i * τ i + α * r i := fun i hi => by
            rw [hs_i i hi]; ring
          rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [he]; ring
      have hsum_ws2 : ∑ i ∈ Finset.univ.erase k, (r k)⁻¹ * r i * (s i) ^ 2 =
          (∑ i ∈ Finset.univ.erase k, (r k)⁻¹ * r i * (τ i) ^ 2) +
          2 * α * (r k)⁻¹ * (∑ i ∈ Finset.univ.erase k, r i * τ i) +
          α ^ 2 * (r k)⁻¹ * ∑ i ∈ Finset.univ.erase k, r i := by
        have h1 : ∀ i ∈ Finset.univ.erase k, (r k)⁻¹ * r i * (s i) ^ 2 =
            (r k)⁻¹ * r i * (τ i) ^ 2 + 2 * α * (r k)⁻¹ * (r i * τ i) + α ^ 2 * (r k)⁻¹ * r i := fun i hi => by
          rw [hs_i i hi]; ring
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum]
      have hsum_shift : ∑ i ∈ Finset.univ.erase k, (τ i + ((m : ℝ) - 1)⁻¹ * τ k) ^ 2 =
          (∑ i ∈ Finset.univ.erase k, (τ i) ^ 2) - ((m : ℝ) - 1)⁻¹ * (τ k) ^ 2 := by
        have h1 : ∀ i ∈ Finset.univ.erase k, (τ i + ((m : ℝ) - 1)⁻¹ * τ k) ^ 2 =
            (τ i) ^ 2 + 2 * ((m : ℝ) - 1)⁻¹ * τ k * τ i + (((m : ℝ) - 1)⁻¹) ^ 2 * (τ k) ^ 2 := fun i _ => by ring
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum, hτ_erase_sum, Finset.sum_const, nsmul_eq_mul, hcard_erase]
        field_simp [hm1_pos.ne']; ring
      rw [hQ_div, hsum_s2, hsum_r_s, hsum_ws2, hT_split, hsum_shift]
      field_simp [(hr k).ne', hm_pos.ne', hm1_pos.ne']; ring
    -- Every summand on the RHS of `hQ_id` is nonnegative!
    have ht1 : 0 ≤ (m : ℝ) / ((m : ℝ) - 1) * (τ k + ((m : ℝ) - 1) / (m : ℝ) * (1 - ((m : ℝ) + 2) * α)) ^ 2 :=
      mul_nonneg (div_nonneg hm_pos.le hm1_pos.le) (sq_nonneg _)
    have ht2 : 0 ≤ ∑ i ∈ Finset.univ.erase k, (τ i + ((m : ℝ) - 1)⁻¹ * τ k) ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    have ht3 : 0 ≤ 2 * ∑ i ∈ Finset.univ.erase k, (r k)⁻¹ * r i * (τ i) ^ 2 :=
      mul_nonneg (by norm_num) <| Finset.sum_nonneg fun i _ =>
        mul_nonneg (mul_nonneg (inv_nonneg.mpr (hr k).le) (hr i).le) (sq_nonneg _)
    have ht4 : 0 ≤ ((m : ℝ) - 1) / (m : ℝ) * (1 - 2 * α) * (((m : ℝ) + 2) * α - 1) :=
      mul_nonneg (mul_nonneg (div_nonneg hm1_pos.le hm_pos.le) (by linarith)) (by linarith)
    have hQ_div_nn : 0 ≤ Q / S ^ 2 := by rw [hQ_id]; linarith
    have hQ_nn : 0 ≤ Q := by
      have := mul_nonneg hQ_div_nn (sq_nonneg S)
      rwa [div_mul_cancel₀ _ (pow_ne_zero 2 hS)] at this
    refine ⟨hQ_nn, fun hQ0 => ?_⟩
    exfalso
    rw [hQ0, zero_div] at hQ_id
    have ht1_0 : (m : ℝ) / ((m : ℝ) - 1) *
        (τ k + ((m : ℝ) - 1) / (m : ℝ) * (1 - ((m : ℝ) + 2) * α)) ^ 2 = 0 := by linarith
    have ht3_0 : ∑ i ∈ Finset.univ.erase k, (r k)⁻¹ * r i * (τ i) ^ 2 = 0 := by linarith
    have hτ_erase_0 : ∀ i ∈ Finset.univ.erase k, τ i = 0 := fun i hi => by
      have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
        mul_nonneg (mul_nonneg (inv_nonneg.mpr (hr k).le) (hr j).le) (sq_nonneg _))).mp ht3_0 i hi
      have hcoef : (r k)⁻¹ * r i ≠ 0 := mul_ne_zero (inv_ne_zero (hr k).ne') (hr i).ne'
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hterm0).resolve_left hcoef)
    have hτk_0 : τ k = 0 := by
      have hsum0 : ∑ i ∈ Finset.univ.erase k, τ i = 0 := Finset.sum_eq_zero hτ_erase_0
      linarith [hτ_erase_sum]
    rw [hτk_0, zero_add] at ht1_0
    have hm_ratio_ne : (m : ℝ) / ((m : ℝ) - 1) ≠ 0 := div_ne_zero hm_pos.ne' hm1_pos.ne'
    have hsq0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp ht1_0).resolve_left hm_ratio_ne)
    have hfac_ne : ((m : ℝ) - 1) / (m : ℝ) ≠ 0 := div_ne_zero hm1_pos.ne' hm_pos.ne'
    have h1 := (mul_eq_zero.mp hsq0).resolve_left hfac_ne
    linarith

/-- Lower bound for the totally symmetric triple sum `∑_{i,j,k} (r i)⁻¹ (r j)⁻¹ (u3 i j k)²`
by its non-distinct-index sub-sum `∑_k (∑_i σ_{k,i}² + 2 ∑_{i ≠ k} (r k)⁻¹ r_i σ_{k,i}²)`. -/
private lemma bcd_triple_sum_ge {m : ℕ} {r : Fin m → ℝ} (hr : ∀ i, 0 < r i)
    {u3 : Fin m → Fin m → Fin m → ℝ}
    (hsym : ∀ i j k, u3 i j k = u3 j i k ∧ u3 i j k = u3 i k j) :
    ∑ k : Fin m, (∑ i : Fin m, ((r i)⁻¹ * u3 i i k) ^ 2 +
        2 * ∑ i ∈ Finset.univ.erase k, (r k)⁻¹ * r i * ((r i)⁻¹ * u3 i i k) ^ 2) ≤
      ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, (r i)⁻¹ * (r j)⁻¹ * (u3 i j k) ^ 2 := by
  let F : Fin m → Fin m → Fin m → ℝ := fun i j k => (r i)⁻¹ * (r j)⁻¹ * (u3 i j k) ^ 2
  have hF_nn : ∀ i j k, 0 ≤ F i j k := fun i j k =>
    mul_nonneg (mul_nonneg (inv_nonneg.mpr (hr i).le) (inv_nonneg.mpr (hr j).le)) (sq_nonneg _)
  have hpt : ∀ i j k : Fin m,
      (if i = j then F i j k else 0) +
      (if i = k ∧ i ≠ j then F i j k else 0) +
      (if j = k ∧ i ≠ j then F i j k else 0) ≤ F i j k := fun i j k => by
    by_cases hij : i = j
    · subst hij; simp
    · by_cases hik : i = k
      · subst hik; simp [hij, Ne.symm hij]
      · by_cases hjk : j = k
        · subst hjk; simp [hij]
        · simp [hij, hik, hjk, hF_nn i j k]
  have hsum_le : ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m,
        ((if i = j then F i j k else 0) +
         (if i = k ∧ i ≠ j then F i j k else 0) +
         (if j = k ∧ i ≠ j then F i j k else 0)) ≤
      ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, F i j k :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => hpt i j k
  -- Evaluate each of the 3 sums explicitly!
  have hs1 : ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, (if i = j then F i j k else 0) =
      ∑ k : Fin m, ∑ i : Fin m, ((r i)⁻¹ * u3 i i k) ^ 2 := by
    have h1 : ∀ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, (if i = j then F i j k else 0) =
        ∑ k : Fin m, F i i k := fun i => by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by dsimp only [F]; ring
  have hs2 : ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, (if i = k ∧ i ≠ j then F i j k else 0) =
      ∑ k : Fin m, ∑ i ∈ Finset.univ.erase k, (r k)⁻¹ * r i * ((r i)⁻¹ * u3 i i k) ^ 2 := by
    have h1 : ∀ i j : Fin m, ∑ k : Fin m, (if i = k ∧ i ≠ j then F i j k else 0) =
        if i ≠ j then F i j i else 0 := fun i j => by
      by_cases hij : i ≠ j
      · simp [hij]
      · simp [hij]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_filter, show Finset.univ.filter (fun i : Fin m => i ≠ k) = Finset.univ.erase k by
      ext i; simp [Finset.mem_erase]]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hu : u3 i k i = u3 i i k := (hsym i k i).2
    dsimp only [F]; rw [hu]; field_simp [(hr i).ne', (hr k).ne']
  have hs3 : ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, (if j = k ∧ i ≠ j then F i j k else 0) =
      ∑ k : Fin m, ∑ i ∈ Finset.univ.erase k, (r k)⁻¹ * r i * ((r i)⁻¹ * u3 i i k) ^ 2 := by
    have h1 : ∀ i j : Fin m, ∑ k : Fin m, (if j = k ∧ i ≠ j then F i j k else 0) =
        if i ≠ j then F i j j else 0 := fun i j => by
      by_cases hij : i ≠ j
      · simp [hij]
      · simp [hij]
    simp_rw [h1]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_filter, show Finset.univ.filter (fun j : Fin m => k ≠ j) = Finset.univ.erase k by
      ext j; simp [Finset.mem_erase, ne_comm]]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hu : u3 k i i = u3 i i k := ((hsym k i i).1).trans (hsym i k i).2
    dsimp only [F]; rw [hu]; field_simp [(hr i).ne', (hr k).ne']
  have hLHS : ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m,
        ((if i = j then F i j k else 0) +
         (if i = k ∧ i ≠ j then F i j k else 0) +
         (if j = k ∧ i ≠ j then F i j k else 0)) =
      ∑ k : Fin m, (∑ i : Fin m, ((r i)⁻¹ * u3 i i k) ^ 2 +
        2 * ∑ i ∈ Finset.univ.erase k, (r k)⁻¹ * r i * ((r i)⁻¹ * u3 i i k) ^ 2) := by
    simp_rw [Finset.sum_add_distrib]
    rw [hs1, hs2, hs3, ← Finset.mul_sum]; ring
  rw [← hLHS]; exact hsum_le

/-- **BCD uniqueness for `1 / (m + 2) < α ≤ 1 / 2` (`2 ≤ m`, i.e., `n = m + 1 ≥ 3`)**:
every smooth strictly convex `L ∈ 𝒦_o` solving `K_L = h_L^{α⁻¹}` is `unitBall (m + 1)`. -/
theorem bcd_uniqueness_unit_le_half {m : ℕ} (hm : 2 ≤ m) {α : ℝ}
    (hα_lo : 1 / ((m : ℝ) + 2) < α) (hα_hi : α ≤ 1 / 2)
    {L : ConvexBody (E (m + 1))} (hL_int : HasOriginInInterior L)
    (hL_sm : L.IsSmoothStrictlyConvex)
    (hK_eq : ∀ u : Sphere (m + 1), L.gaussCurvature u = (L.innerSupportFun u.1) ^ α⁻¹) :
    L = unitBall (m + 1) := by
  have hα_pos : 0 < α := lt_trans (by positivity) hα_lo
  -- Step 1: Pointwise nonnegativity `0 ≤ bcdOp α (2 * α) h Z x` AND equality implies `∇_tan h(x) = 0`.
  have hpoint : ∀ x : Sphere (m + 1),
      0 ≤ bcdOp α (2 * α) L.innerSupportFun (bcdZ m α L.innerSupportFun) x.1 ∧
      (bcdOp α (2 * α) L.innerSupportFun (bcdZ m α L.innerSupportFun) x.1 = 0 →
        ∀ v : E (m + 1), ⟪x.1, v⟫ = 0 → ⟪∇ L.innerSupportFun x.1, v⟫ = 0) := by
    intro x
    obtain ⟨Q, r, hQ_np, hr_pos, hdiag⟩ := exists_orth_diag_hessian hL_sm.isC2Plus x
    obtain ⟨hsupp, hL'_int, hL'_sm, hK'_eq, hZ'_eq, _, hgnom⟩ := orthRotate_props hL_int hL_sm Q
    set L' := linearImage (Q.symm : E (m + 1) →ₗ[ℝ] E (m + 1)) L
    have hK'_sol : ∀ u : Sphere (m + 1), L'.gaussCurvature u = (L'.innerSupportFun u.1) ^ α⁻¹ := fun u => by
      rw [hK'_eq u, hK_eq _, hsupp u.1]; rfl
    have hdiag' : ∀ i : Fin m,
        fderiv ℝ (∇ (gnomonicSupportFn L' (LinearIsometryEquiv.refl ℝ (E (m + 1))))) 0
          (EuclideanSpace.single i 1) = r i • EuclideanSpace.single i 1 := by
      rw [hgnom]; exact hdiag
    have hnp_ne : northPoleVec m ≠ 0 := norm_pos_iff.mp (by rw [norm_northPoleVec]; exact one_pos)
    have hop_rot : bcdOp α (2 * α) L'.innerSupportFun (bcdZ m α L'.innerSupportFun) (northPoleVec m) =
        bcdOp α (2 * α) L.innerSupportFun (bcdZ m α L.innerSupportFun) x.1 := by
      have h1 : bcdOp α (2 * α) (fun w => L.innerSupportFun (Q w))
          (fun w => bcdZ m α L.innerSupportFun (Q w)) (northPoleVec m) =
          bcdOp α (2 * α) L.innerSupportFun (bcdZ m α L.innerSupportFun) x.1 := by
        rw [← hQ_np]
        exact bcdOp_comp_orth hL_sm.isC2Plus α (2 * α) ((contDiffOn_bcdZ hL_sm α).of_le (by simp)) Q hnp_ne
      rw [← h1]
      have hheq : L'.innerSupportFun = fun w => L.innerSupportFun (Q w) := funext hsupp
      have hZev : bcdZ m α L'.innerSupportFun =ᶠ[𝓝 (northPoleVec m)]
          fun w => bcdZ m α L.innerSupportFun (Q w) :=
        Filter.eventually_of_mem (isClosed_singleton.isOpen_compl.mem_nhds hnp_ne) fun w hw => hZ'_eq α w hw
      have hgrad_Z : ∇ (bcdZ m α L'.innerSupportFun) =ᶠ[𝓝 (northPoleVec m)]
          ∇ (fun w => bcdZ m α L.innerSupportFun (Q w)) := by
        filter_upwards [hZev.eventuallyEq_nhds] with w hw
        rw [gradient, gradient, hw.fderiv_eq]
      rw [bcdOp, bcdOp, hgrad_Z.self_of_nhds, hgrad_Z.fderiv_eq, hheq]
    obtain ⟨hu3_symm, hEq1, hdZ1, _, heval_pos⟩ :=
      bcdOp_bcdZ_at_northPole hL'_int hL'_sm hα_pos hK'_sol hr_pos hdiag'
    let u := gnomonicSupportFn L' (LinearIsometryEquiv.refl ℝ (E (m + 1)))
    let e : Fin m → E m := fun i => EuclideanSpace.single i 1
    let u1 : Fin m → ℝ := fun i => fderiv ℝ u 0 (e i)
    let u3 : Fin m → Fin m → Fin m → ℝ := fun i j k =>
      fderiv ℝ (fun y => fderiv ℝ (fderiv ℝ u) y (e i) (e j)) 0 (e k)
    let T : ℝ := ∑ k : Fin m, r k
    have hu0_pos : 0 < u 0 := gnomonicSupportFn_pos_of_hasOriginInInterior hL'_int _ 0
    let σ : Fin m → Fin m → ℝ := fun k i => (r i)⁻¹ * u3 i i k
    have hS_eq : ∀ k : Fin m, ∑ i : Fin m, σ k i = -α⁻¹ * (u1 k / u 0) := hEq1
    have hu1_eq : ∀ k : Fin m, u1 k = -α * u 0 * ∑ i : Fin m, σ k i := fun k => by
      have h1 := hS_eq k
      field_simp [hα_pos.ne', hu0_pos.ne'] at h1 ⊢; linarith
    -- Define `Q_k` for each `k` matching `bcd_lemma_3_1` and show `α * (u 0)^2 * ∑ k, Q_k ≤ bcdOp`.
    let Qk : Fin m → ℝ := fun k =>
      let S := ∑ i : Fin m, σ k i
      ∑ i : Fin m, (σ k i) ^ 2 +
      2 * ∑ i ∈ Finset.univ.erase k, (r k)⁻¹ * r i * (σ k i) ^ 2 -
      4 * α * (r k)⁻¹ * (∑ i : Fin m, r i * σ k i + (((m : ℝ) * α - 1) * r k - α * T) * S) * S -
      2 * α ^ 2 * (r k)⁻¹ * T * S ^ 2 +
      (2 * (m : ℝ) * α ^ 2 + ((m : ℝ) - 1) * α - 1) * S ^ 2
    have hQk_ge : α * (u 0) ^ 2 * ∑ k : Fin m, Qk k ≤
        bcdOp α (2 * α) L'.innerSupportFun (bcdZ m α L'.innerSupportFun) (northPoleVec m) := by
      rw [heval_pos]
      have htri := bcd_triple_sum_ge hr_pos hu3_symm
      have htri_mul := mul_le_mul_of_nonneg_left htri (mul_nonneg hα_pos.le (sq_nonneg (u 0)))
      have hmatch : α * (u 0) ^ 2 * ∑ k : Fin m, Qk k =
          4 * α * ∑ k : Fin m, (r k)⁻¹ * u1 k * fderiv ℝ (fun y => bcdZ m α L'.innerSupportFun (gnomonicLift y)) 0 (e k) +
          α * (u 0) ^ 2 * ∑ k : Fin m, (∑ i : Fin m, (σ k i) ^ 2 +
            2 * ∑ i ∈ Finset.univ.erase k, (r k)⁻¹ * r i * (σ k i) ^ 2) -
          2 * α * T * ∑ k : Fin m, (r k)⁻¹ * (u1 k) ^ 2 +
          (2 * (m : ℝ) * α + (m : ℝ) - 1 - α⁻¹) * ∑ k : Fin m, (u1 k) ^ 2 := by
        have hm1 : α * (u 0) ^ 2 * ∑ k : Fin m, Qk k = ∑ k : Fin m, α * (u 0) ^ 2 * Qk k :=
          Finset.mul_sum ..
        have hm2 : 4 * α * ∑ k : Fin m, (r k)⁻¹ * u1 k *
              fderiv ℝ (fun y => bcdZ m α L'.innerSupportFun (gnomonicLift y)) 0 (e k) =
            ∑ k : Fin m, 4 * α * ((r k)⁻¹ * u1 k *
              fderiv ℝ (fun y => bcdZ m α L'.innerSupportFun (gnomonicLift y)) 0 (e k)) :=
          Finset.mul_sum ..
        have hm3 : α * (u 0) ^ 2 * ∑ k : Fin m, (∑ i : Fin m, (σ k i) ^ 2 +
              2 * ∑ i ∈ Finset.univ.erase k, (r k)⁻¹ * r i * (σ k i) ^ 2) =
            ∑ k : Fin m, α * (u 0) ^ 2 * (∑ i : Fin m, (σ k i) ^ 2 +
              2 * ∑ i ∈ Finset.univ.erase k, (r k)⁻¹ * r i * (σ k i) ^ 2) :=
          Finset.mul_sum ..
        have hm4 : 2 * α * T * ∑ k : Fin m, (r k)⁻¹ * (u1 k) ^ 2 =
            ∑ k : Fin m, 2 * α * T * ((r k)⁻¹ * (u1 k) ^ 2) :=
          Finset.mul_sum ..
        have hm5 : (2 * (m : ℝ) * α + (m : ℝ) - 1 - α⁻¹) * ∑ k : Fin m, (u1 k) ^ 2 =
            ∑ k : Fin m, (2 * (m : ℝ) * α + (m : ℝ) - 1 - α⁻¹) * (u1 k) ^ 2 :=
          Finset.mul_sum ..
        rw [hm1, hm2, hm3, hm4, hm5, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hdZ1' : ∀ k : Fin m, fderiv ℝ (fun y => bcdZ m α L'.innerSupportFun (gnomonicLift y)) 0 (e k) =
            u 0 * ∑ i : Fin m, u3 i i k + T * u1 k - ((m : ℝ) * α - 1) / α * (r k * u1 k) := hdZ1
        rw [hdZ1' k]
        have hsum_rσ : ∑ i : Fin m, r i * σ k i = ∑ i : Fin m, u3 i i k :=
          Finset.sum_congr rfl fun i _ => by dsimp only [σ]; exact mul_inv_cancel_left₀ (hr_pos i).ne' _
        dsimp only [Qk]
        rw [hsum_rσ, hu1_eq k]
        field_simp [hα_pos.ne', hu0_pos.ne', (hr_pos k).ne']; ring
      rw [hmatch]; linarith
    have hQk_lem : ∀ k : Fin m, 0 ≤ Qk k ∧ (Qk k = 0 → ∑ i : Fin m, σ k i = 0) :=
      fun k => bcd_lemma_3_1 hm hα_lo hα_hi hr_pos k (σ k)
    have hop_nn : 0 ≤ bcdOp α (2 * α) L.innerSupportFun (bcdZ m α L.innerSupportFun) x.1 := by
      rw [← hop_rot]
      exact (mul_nonneg (mul_nonneg hα_pos.le (sq_nonneg (u 0)))
        (Finset.sum_nonneg fun k _ => (hQk_lem k).1)).trans hQk_ge
    refine ⟨hop_nn, fun hop0 => ?_⟩
    rw [← hop_rot] at hop0
    have hsum_Qk_0 : ∑ k : Fin m, Qk k = 0 := by
      have hle : α * (u 0) ^ 2 * ∑ k : Fin m, Qk k ≤ 0 := by linarith
      have hge : 0 ≤ ∑ k : Fin m, Qk k := Finset.sum_nonneg fun k _ => (hQk_lem k).1
      have hpos_fac : 0 < α * (u 0) ^ 2 := mul_pos hα_pos (sq_pos_of_pos hu0_pos)
      nlinarith
    have hu1_zero : ∀ k : Fin m, u1 k = 0 := fun k => by
      have hQk0 : Qk k = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => (hQk_lem j).1).mp hsum_Qk_0 k (Finset.mem_univ k)
      rw [hu1_eq k, (hQk_lem k).2 hQk0, mul_zero]
    -- Translate `u1 k = 0` for all `k` back to `⟪∇ h_L x, v⟫ = 0` for all `v ⊥ x`!
    intro v hv
    have hu_eq' : u = fun y => L'.innerSupportFun (gnomonicLift y) := funext fun y => by
      dsimp only [u, gnomonicSupportFn]; exact supportFn_eq_innerSupportFun L' _
    have hgrad_u0 : ∇ u 0 = gnomonicProj m (∇ L'.innerSupportFun (northPoleVec m)) := by
      have hd : DifferentiableAt ℝ L'.innerSupportFun (northPoleVec m) :=
        ((ConvexBody.isC2Plus_iff.mp hL'_sm.isC2Plus).1.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hnp_ne)).differentiableAt (by norm_num)
      have hfd : HasFDerivAt u ((fderiv ℝ L'.innerSupportFun (northPoleVec m)).comp
          (gnomonicEmbed m).toContinuousLinearMap) 0 := by
        rw [hu_eq']
        have hd0 : HasFDerivAt L'.innerSupportFun (fderiv ℝ L'.innerSupportFun (northPoleVec m))
            (gnomonicLift (0 : E m)) := by simpa [gnomonicLift] using hd.hasFDerivAt
        exact hd0.comp (0 : E m) (hasFDerivAt_gnomonicLift 0)
      have hgr : HasGradientAt u (gnomonicProj m (∇ L'.innerSupportFun (northPoleVec m))) 0 := by
        rw [hasGradientAt_iff_hasFDerivAt]
        convert hfd using 1; ext w
        simp only [toDual_apply_apply, ContinuousLinearMap.comp_apply,
          LinearIsometry.coe_toContinuousLinearMap, ← inner_gnomonicEmbed_right]
        rw [hd.hasGradientAt.hasFDerivAt.fderiv]; rfl
      exact hgr.gradient
    have hgrad_u0_zero : ∇ u 0 = 0 := by
      have hu_diff : DifferentiableAt ℝ u 0 := by
        rw [hu_eq']
        exact (((ConvexBody.isC2Plus_iff.mp hL'_sm.isC2Plus).1.comp ((contDiff_gnomonicLift m).of_le (by simp)).contDiffOn
          fun y _ => gnomonicLift_ne_zero y).contDiffAt (isOpen_univ.mem_nhds (mem_univ 0))).differentiableAt (by norm_num)
      ext k
      have h1 := hu1_zero k
      dsimp only [u1] at h1
      rw [hu_diff.hasGradientAt.hasFDerivAt.fderiv, toDual_apply_apply] at h1
      change ⟪∇ u 0, EuclideanSpace.single k (1 : ℝ)⟫ = 0 at h1
      rw [EuclideanSpace.inner_single_right] at h1
      simpa using h1
    have hQv_last : (Q.symm v) (Fin.last m) = 0 := by
      rw [← hQ_np, ← Q.symm.inner_map_map, Q.symm_apply_apply, northPoleVec,
        EuclideanSpace.inner_single_left] at hv
      simpa using hv
    have hQv_emb : Q.symm v = gnomonicEmbed m (gnomonicProj m (Q.symm v)) := by
      ext j; refine Fin.lastCases ?_ (fun k => ?_) j
      · simp [hQv_last]
      · simp [gnomonicProj, Fin.init]
    have hgrad_rot : ∇ L'.innerSupportFun (northPoleVec m) = Q.symm (∇ L.innerSupportFun x.1) := by
      have hx_ne : x.1 ≠ 0 := norm_pos_iff.mp (by rw [mem_sphere_zero_iff_norm.mp x.2]; exact one_pos)
      have hd : DifferentiableAt ℝ L.innerSupportFun x.1 :=
        ((ConvexBody.isC2Plus_iff.mp hL_sm.isC2Plus).1.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hx_ne)).differentiableAt (by norm_num)
      have hfd : HasFDerivAt L'.innerSupportFun ((fderiv ℝ L.innerSupportFun x.1).comp Q.toContinuousLinearMap) (northPoleVec m) := by
        rw [show L'.innerSupportFun = fun w => L.innerSupportFun (Q w) from funext hsupp]
        have h1 : HasFDerivAt L.innerSupportFun (fderiv ℝ L.innerSupportFun x.1) (Q (northPoleVec m)) := by
          rw [hQ_np]; exact hd.hasFDerivAt
        simpa [Function.comp_def] using h1.comp (northPoleVec m) Q.toContinuousLinearMap.hasFDerivAt
      have hgr : HasGradientAt L'.innerSupportFun (Q.symm (∇ L.innerSupportFun x.1)) (northPoleVec m) := by
        rw [hasGradientAt_iff_hasFDerivAt]
        convert hfd using 1; ext w
        simp only [toDual_apply_apply, ContinuousLinearMap.comp_apply]
        rw [← Q.inner_map_map, Q.apply_symm_apply, hd.hasGradientAt.hasFDerivAt.fderiv]; rfl
      exact hgr.gradient
    rw [← Q.symm.inner_map_map, ← hgrad_rot, hQv_emb, inner_gnomonicEmbed_right, ← hgrad_u0,
      hgrad_u0_zero, inner_zero_left]
  -- Step 2: By global strong maximum principle, `bcdZ` is constant on `𝕊^m` (hence on `{0}ᶜ`), so `bcdOp = 0`!
  have hZ_cd2 : ContDiffOn ℝ 2 (bcdZ m α L.innerSupportFun) ({0}ᶜ : Set (E (m + 1))) :=
    (contDiffOn_bcdZ hL_sm α).of_le (by simp)
  have hZ_hom : ∀ z (t : ℝ), 0 < t →
      bcdZ m α L.innerSupportFun (t • z) = bcdZ m α L.innerSupportFun z := fun z t ht => by
    by_cases hz : z = 0
    · subst hz; simp
    · exact bcdZ_smul_pos hL_sm.isC2Plus α hz ht
  obtain ⟨C, hZ_const⟩ := eq_const_of_bcdOp_nonneg (by omega : 1 ≤ m) hL_int hL_sm.isC2Plus hα_pos
    hZ_cd2 hZ_hom (fun x => (hpoint x).1)
  have hZ_const_compl : ∀ z : E (m + 1), z ≠ 0 → bcdZ m α L.innerSupportFun z = C := fun z hz => by
    have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
    let u : Sphere (m + 1) := ⟨‖z‖⁻¹ • z, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hzn.le),
        inv_mul_cancel₀ hzn.ne']⟩
    have hz_eq : z = ‖z‖ • u.1 := by dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hzn.ne', one_smul]
    rw [hz_eq, hZ_hom u.1 ‖z‖ hzn]; exact hZ_const u
  have hgrad0 : ∀ (x : Sphere (m + 1)) (v : E (m + 1)),
      ⟪x.1, v⟫ = 0 → ⟪∇ L.innerSupportFun x.1, v⟫ = 0 := fun x => by
    refine (hpoint x).2 ?_
    have hx_ne : x.1 ≠ 0 := norm_pos_iff.mp (by rw [mem_sphere_zero_iff_norm.mp x.2]; exact one_pos)
    have hZev : bcdZ m α L.innerSupportFun =ᶠ[𝓝 x.1] fun _ => C :=
      Filter.eventually_of_mem (isClosed_singleton.isOpen_compl.mem_nhds hx_ne) fun w hw => hZ_const_compl w hw
    have hgr_ev : ∇ (bcdZ m α L.innerSupportFun) =ᶠ[𝓝 x.1] fun _ => (0 : E (m + 1)) := by
      filter_upwards [hZev.eventuallyEq_nhds] with w hw
      rw [gradient, hw.fderiv_eq, (hasFDerivAt_const C w).fderiv]; simp
    have hgr0 : ∇ (bcdZ m α L.innerSupportFun) x.1 = 0 := hgr_ev.self_of_nhds
    have hfd0 : fderiv ℝ (∇ (bcdZ m α L.innerSupportFun)) x.1 = 0 := by
      rw [hgr_ev.fderiv_eq, (hasFDerivAt_const (0 : E (m + 1)) x.1).fderiv]
    rw [bcdOp, hgr0, hfd0]
    simp
  -- Step 3: `∇_tan h = 0` everywhere implies `L = r₀ • unitBall (m + 1)`, and `K = h^{α⁻¹}` forces `r₀ = 1`!
  obtain ⟨r₀, hr₀, hL_ball⟩ := eq_smul_unitBall_of_tangential_grad_zero (by omega : 1 ≤ m) hL_int (ConvexBody.isC2Plus_iff.mp hL_sm.isC2Plus).1 hgrad0
  exact eq_unitBall_of_eq_smul_unitBall hα_pos hK_eq hr₀ hL_ball

end LowAlpha

/-! ### Section 2: High-Exponent Case `1 / 2 < α` (`2 ≤ m`) -/

section HighAlpha

/-- At `northPoleVec m` in a diagonalized chart (`D² u(0) = diag(r)` with `0 < r i`), the operator
norm `‖D² h(northPoleVec m)‖` equals `r i₁` where `i₁` maximizes `r`. -/
private lemma opNorm_hessian_eq_max_diag {m : ℕ} {L : ConvexBody (E (m + 1))} (hL : L.IsC2Plus)
    {r : Fin m → ℝ} (hr : ∀ i, 0 < r i)
    (hdiag : ∀ i : Fin m,
      fderiv ℝ (∇ (gnomonicSupportFn L (LinearIsometryEquiv.refl ℝ (E (m + 1))))) 0
        (EuclideanSpace.single i 1) = r i • EuclideanSpace.single i 1)
    {i₁ : Fin m} (hi₁ : ∀ i : Fin m, r i ≤ r i₁) :
    ‖fderiv ℝ (∇ L.innerSupportFun) (northPoleVec m)‖ = r i₁ := by
  have hnp_ne : northPoleVec m ≠ 0 := norm_pos_iff.mp (by rw [norm_northPoleVec]; exact one_pos)
  have hh_hom : ∀ z (t : ℝ), 0 ≤ t → L.innerSupportFun (t • z) = t * L.innerSupportFun z :=
    fun z _ ht => L.innerSupportFun_smul_of_nonneg z ht
  have hkill := ConvexBody.fderiv_gradient_self (ConvexBody.isC2Plus_iff.mp hL).1 hh_hom hnp_ne
  have hsymm := ConvexBody.inner_fderiv_gradient_symm (ConvexBody.isC2Plus_iff.mp hL).1 hnp_ne
  let u := gnomonicSupportFn L (LinearIsometryEquiv.refl ℝ (E (m + 1)))
  have hu_eq : u = fun y => L.innerSupportFun (gnomonicLift y) := funext fun y => by
    dsimp only [u, gnomonicSupportFn]; exact supportFn_eq_innerSupportFun L _
  have hhess_u : fderiv ℝ (∇ u) 0 =
      (gnomonicProj m).toContinuousLinearMap.comp
        ((fderiv ℝ (∇ L.innerSupportFun) (northPoleVec m)).comp (gnomonicEmbed m).toContinuousLinearMap) := by
    have hgrad_u : ∀ y : E m, ∇ u y = gnomonicProj m (∇ L.innerSupportFun (gnomonicLift y)) := fun y => by
      have hd : DifferentiableAt ℝ L.innerSupportFun (gnomonicLift y) :=
        ((ConvexBody.isC2Plus_iff.mp hL).1.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds (gnomonicLift_ne_zero y))).differentiableAt (by norm_num)
      have hfd : HasFDerivAt u ((fderiv ℝ L.innerSupportFun (gnomonicLift y)).comp
          (gnomonicEmbed m).toContinuousLinearMap) y := by
        rw [hu_eq]; exact hd.hasFDerivAt.comp y (hasFDerivAt_gnomonicLift y)
      have hgr : HasGradientAt u (gnomonicProj m (∇ L.innerSupportFun (gnomonicLift y))) y := by
        rw [hasGradientAt_iff_hasFDerivAt]
        convert hfd using 1; ext v
        simp only [toDual_apply_apply, ContinuousLinearMap.comp_apply,
          LinearIsometry.coe_toContinuousLinearMap, ← inner_gnomonicEmbed_right]
        rw [hd.hasGradientAt.hasFDerivAt.fderiv]; rfl
      exact hgr.gradient
    have hgr_diff : DifferentiableAt ℝ (∇ L.innerSupportFun) (northPoleVec m) := by
      have h1 : ContDiffOn ℝ 1 (∇ L.innerSupportFun) ({0}ᶜ : Set (E (m + 1))) :=
        (toDual ℝ (E (m + 1))).symm.contDiff.comp_contDiffOn
          ((ConvexBody.isC2Plus_iff.mp hL).1.fderiv_of_isOpen isClosed_singleton.isOpen_compl le_rfl)
      exact (h1.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hnp_ne)).differentiableAt one_ne_zero
    rw [show ∇ u = fun y => gnomonicProj m (∇ L.innerSupportFun (gnomonicLift y)) from funext hgrad_u]
    have hgr0 : HasFDerivAt (∇ L.innerSupportFun) (fderiv ℝ (∇ L.innerSupportFun) (northPoleVec m))
        (gnomonicLift (0 : E m)) := by simpa [gnomonicLift] using hgr_diff.hasFDerivAt
    exact ((gnomonicProj m).toContinuousLinearMap.hasFDerivAt.comp 0
      (hgr0.comp 0 (hasFDerivAt_gnomonicLift 0))).fderiv
  let b0 := EuclideanSpace.basisFun (Fin (m + 1)) ℝ
  have hH_b : ∀ i : Fin m,
      fderiv ℝ (∇ L.innerSupportFun) (northPoleVec m) (b0 i.castSucc) = r i • b0 i.castSucc := fun i => by
    have hlast : (fderiv ℝ (∇ L.innerSupportFun) (northPoleVec m) (b0 i.castSucc)) (Fin.last m) = 0 := by
      have h1 : ⟪northPoleVec m, fderiv ℝ (∇ L.innerSupportFun) (northPoleVec m) (b0 i.castSucc)⟫ = 0 := by
        rw [← hsymm, hkill, inner_zero_left]
      simpa [northPoleVec, EuclideanSpace.inner_single_left] using h1
    have hbi : gnomonicEmbed m (EuclideanSpace.single i (1 : ℝ)) = b0 i.castSucc := by
      ext j; refine Fin.lastCases ?_ (fun k => ?_) j
      · simp [b0, (Fin.castSucc_ne_last i).symm]
      · simp [b0]
    have hproj : gnomonicProj m (fderiv ℝ (∇ L.innerSupportFun) (northPoleVec m) (b0 i.castSucc)) =
        r i • EuclideanSpace.single i (1 : ℝ) := by
      have h1 := hdiag i; rw [show gnomonicSupportFn L (LinearIsometryEquiv.refl ℝ (E (m + 1))) = u from rfl,
        hhess_u] at h1
      simpa [hbi] using h1
    ext j; refine Fin.lastCases ?_ (fun k => ?_) j
    · rw [hlast]; simp [b0, (Fin.castSucc_ne_last i).symm]
    · have hk := congrArg (fun z : E m => z k) hproj
      simpa [gnomonicProj, Fin.init, b0] using hk
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (hr i₁).le fun v => ?_
    have hv_exp : v = (∑ i : Fin m, v i.castSucc • b0 i.castSucc) + v (Fin.last m) • northPoleVec m := by
      ext j; refine Fin.lastCases ?_ (fun k => ?_) j
      · simp [b0, northPoleVec, Fin.castSucc_ne_last]
      · simp [b0, northPoleVec, Pi.single_apply]
    have hHv : fderiv ℝ (∇ L.innerSupportFun) (northPoleVec m) v =
        ∑ i : Fin m, (r i * v i.castSucc) • b0 i.castSucc := by
      conv_lhs => rw [hv_exp]
      rw [map_add, map_sum, map_smul, hkill, smul_zero, add_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, hH_b i, smul_smul]; ring_nf
    have hsq : ‖fderiv ℝ (∇ L.innerSupportFun) (northPoleVec m) v‖ ^ 2 ≤ (r i₁ * ‖v‖) ^ 2 := by
      rw [hHv, EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc,
        Fin.sum_univ_castSucc]
      have hlast0 : (∑ i : Fin m, (r i * v i.castSucc) • b0 i.castSucc) (Fin.last m) = 0 := by
        simp [b0, Fin.castSucc_ne_last]
      have hcoord : ∀ j : Fin m,
          (∑ i : Fin m, (r i * v i.castSucc) • b0 i.castSucc) j.castSucc = r j * v j.castSucc := fun j => by
        simp [b0, Pi.single_apply]
      rw [hlast0, norm_zero, zero_pow two_ne_zero, add_zero, mul_add, Finset.mul_sum]
      refine (Finset.sum_le_sum fun j _ => ?_).trans (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
      rw [hcoord j, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, mul_pow]
      exact mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith [hr j, hr i₁]) (hi₁ j)) (sq_nonneg _)
    nlinarith [norm_nonneg (fderiv ℝ (∇ L.innerSupportFun) (northPoleVec m) v),
      mul_nonneg (hr i₁).le (norm_nonneg v)]
  · have h1 := (fderiv ℝ (∇ L.innerSupportFun) (northPoleVec m)).le_opNorm (b0 i₁.castSucc)
    rw [hH_b i₁, norm_smul, Real.norm_of_nonneg (hr i₁).le, b0.orthonormal.1 i₁.castSucc, mul_one, mul_one] at h1
    exact h1

/-- Global comparison `bcdZ ≤ m * bcdW` on `𝕊^m` (`1 ≤ m`), with equality at umbilic points. -/
private lemma bcdZ_le_mul_bcdW {m : ℕ} (hm : 1 ≤ m) {L : ConvexBody (E (m + 1))}
    (hL_int : HasOriginInInterior L) (hL_sm : L.IsSmoothStrictlyConvex) (α : ℝ)
    (x : Sphere (m + 1)) :
    bcdZ m α L.innerSupportFun x.1 ≤ (m : ℝ) * bcdW m α L.innerSupportFun x.1 := by
  obtain ⟨Q, r, hQ_np, hr_pos, hdiag⟩ := exists_orth_diag_hessian hL_sm.isC2Plus x
  obtain ⟨hsupp, hL'_int, hL'_sm, _, hZ'_eq, hW'_eq, hgnom⟩ := orthRotate_props hL_int hL_sm Q
  set L' := linearImage (Q.symm : E (m + 1) →ₗ[ℝ] E (m + 1)) L
  have hnp_ne : northPoleVec m ≠ 0 := norm_pos_iff.mp (by rw [norm_northPoleVec]; exact one_pos)
  rw [← hQ_np, ← hZ'_eq α _ hnp_ne, ← hW'_eq α _ hnp_ne]
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨i₁, _, hi₁⟩ := Finset.exists_max_image Finset.univ r hne
  have hdiag' : ∀ i : Fin m,
      fderiv ℝ (∇ (gnomonicSupportFn L' (LinearIsometryEquiv.refl ℝ (E (m + 1))))) 0
        (EuclideanSpace.single i 1) = r i • EuclideanSpace.single i 1 := by
    rw [hgnom]; exact hdiag
  have hnorm_eq := opNorm_hessian_eq_max_diag hL'_sm.isC2Plus hr_pos hdiag' (fun i => hi₁ i (Finset.mem_univ i))
  have htr_eq : LinearMap.trace ℝ (E (m + 1)) (fderiv ℝ (∇ L'.innerSupportFun) (northPoleVec m)).toLinearMap =
      ∑ i : Fin m, r i := by
    let b0 := EuclideanSpace.basisFun (Fin (m + 1)) ℝ
    have hZ0 := bcdZ_gnomonicLift_eq hL'_sm.isC2Plus α (0 : E m)
    have hgnom0 : gnomonicLift (0 : E m) = northPoleVec m := by simp [gnomonicLift]
    rw [hgnom0] at hZ0
    -- Extract trace directly from `bcdZ_gnomonicLift_eq` at `0` using `α = 1 / m`? Simpler: direct trace!
    rw [LinearMap.trace_eq_matrix_trace ℝ b0.toBasis, Matrix.trace, Fin.sum_univ_castSucc]
    have hlast : LinearMap.toMatrix b0.toBasis b0.toBasis
        (fderiv ℝ (∇ L'.innerSupportFun) (northPoleVec m)).toLinearMap (Fin.last m) (Fin.last m) = 0 := by
      change (fderiv ℝ (∇ L'.innerSupportFun) (northPoleVec m) (northPoleVec m)) (Fin.last m) = 0
      rw [ConvexBody.fderiv_gradient_self (ConvexBody.isC2Plus_iff.mp hL'_sm.isC2Plus).1
        (fun z _ ht => L'.innerSupportFun_smul_of_nonneg z ht) hnp_ne]; rfl
    simp only [Matrix.diag_apply]
    rw [hlast, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hbi : gnomonicEmbed m (EuclideanSpace.single i (1 : ℝ)) = b0 i.castSucc := by
      ext j; refine Fin.lastCases ?_ (fun k => ?_) j
      · simp [b0, (Fin.castSucc_ne_last i).symm]
      · simp [b0]
    have h1 : (fderiv ℝ (∇ L'.innerSupportFun) (northPoleVec m) (b0 i.castSucc)) i.castSucc =
        ⟪fderiv ℝ (∇ L'.innerSupportFun) (northPoleVec m) (b0 i.castSucc), b0 i.castSucc⟫ := by
      have hb : b0 i.castSucc = EuclideanSpace.single i.castSucc (1 : ℝ) := by simp [b0]
      rw [show ⟪fderiv ℝ (∇ L'.innerSupportFun) (northPoleVec m) (b0 i.castSucc), b0 i.castSucc⟫ =
          ⟪fderiv ℝ (∇ L'.innerSupportFun) (northPoleVec m) (b0 i.castSucc),
            EuclideanSpace.single i.castSucc (1 : ℝ)⟫ by rw [hb],
        EuclideanSpace.inner_single_right]
      simp
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr]
    change (fderiv ℝ (∇ L'.innerSupportFun) (northPoleVec m) (b0 i.castSucc)) i.castSucc = r i
    rw [h1, ← hbi]
    let u := gnomonicSupportFn L' (LinearIsometryEquiv.refl ℝ (E (m + 1)))
    have hu_eq : u = fun y => L'.innerSupportFun (gnomonicLift y) := funext fun y => by
      dsimp only [u, gnomonicSupportFn]; exact supportFn_eq_innerSupportFun L' _
    have hgrad_u : ∀ y : E m, ∇ u y = gnomonicProj m (∇ L'.innerSupportFun (gnomonicLift y)) := fun y => by
      have hd := ((ConvexBody.isC2Plus_iff.mp hL'_sm.isC2Plus).1.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds
        (gnomonicLift_ne_zero y))).differentiableAt (by norm_num)
      have hfd : HasFDerivAt u ((fderiv ℝ L'.innerSupportFun (gnomonicLift y)).comp
          (gnomonicEmbed m).toContinuousLinearMap) y := by
        rw [hu_eq]; exact hd.hasFDerivAt.comp y (hasFDerivAt_gnomonicLift y)
      have hgr : HasGradientAt u (gnomonicProj m (∇ L'.innerSupportFun (gnomonicLift y))) y := by
        rw [hasGradientAt_iff_hasFDerivAt]
        convert hfd using 1; ext v
        simp only [toDual_apply_apply, ContinuousLinearMap.comp_apply,
          LinearIsometry.coe_toContinuousLinearMap, ← inner_gnomonicEmbed_right]
        rw [hd.hasGradientAt.hasFDerivAt.fderiv]; rfl
      exact hgr.gradient
    have hgr_diff : DifferentiableAt ℝ (∇ L'.innerSupportFun) (northPoleVec m) := by
      have h1 : ContDiffOn ℝ 1 (∇ L'.innerSupportFun) ({0}ᶜ : Set (E (m + 1))) :=
        (toDual ℝ (E (m + 1))).symm.contDiff.comp_contDiffOn
          ((ConvexBody.isC2Plus_iff.mp hL'_sm.isC2Plus).1.fderiv_of_isOpen isClosed_singleton.isOpen_compl le_rfl)
      exact (h1.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hnp_ne)).differentiableAt one_ne_zero
    have hhess_u : fderiv ℝ (∇ u) 0 =
        (gnomonicProj m).toContinuousLinearMap.comp
          ((fderiv ℝ (∇ L'.innerSupportFun) (northPoleVec m)).comp (gnomonicEmbed m).toContinuousLinearMap) := by
      rw [show ∇ u = fun y => gnomonicProj m (∇ L'.innerSupportFun (gnomonicLift y)) from funext hgrad_u]
      have hgr0 : HasFDerivAt (∇ L'.innerSupportFun) (fderiv ℝ (∇ L'.innerSupportFun) (northPoleVec m))
          (gnomonicLift (0 : E m)) := by simpa [gnomonicLift] using hgr_diff.hasFDerivAt
      exact ((gnomonicProj m).toContinuousLinearMap.hasFDerivAt.comp 0
        (hgr0.comp 0 (hasFDerivAt_gnomonicLift 0))).fderiv
    have h2 : ⟪fderiv ℝ (∇ L'.innerSupportFun) (northPoleVec m) (gnomonicEmbed m (EuclideanSpace.single i 1)),
        gnomonicEmbed m (EuclideanSpace.single i 1)⟫ = ⟪fderiv ℝ (∇ u) 0 (EuclideanSpace.single i 1),
        EuclideanSpace.single i 1⟫ := by
      rw [hhess_u]
      simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
        LinearIsometry.coe_toContinuousLinearMap, ← inner_gnomonicEmbed_right]
    rw [h2, hdiag' i, real_inner_smul_left, real_inner_self_eq_norm_sq]
    simp
  have hh_pos : 0 < L'.innerSupportFun (northPoleVec m) := by
    let u0 : Sphere (m + 1) := ⟨northPoleVec m, by simp [northPoleVec]⟩
    change 0 < L'.innerSupportFun u0.1
    rw [← supportFn_eq_innerSupportFun]
    exact supportOnSphere_pos_of_hasOriginInInterior hL'_int u0
  have hsum_le : ∑ i : Fin m, r i ≤ (m : ℝ) * r i₁ := by
    calc ∑ i : Fin m, r i ≤ ∑ _i : Fin m, r i₁ := Finset.sum_le_sum fun i _ => hi₁ i (Finset.mem_univ i)
      _ = (m : ℝ) * r i₁ := by simp
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [bcdZ, bcdW, htr_eq, hnorm_eq]
  have hcoef : (m : ℝ) * (((m : ℝ) * α - 1) / (2 * (m : ℝ) * α)) = ((m : ℝ) * α - 1) / (2 * α) := by
    field_simp [hm_ne]
  have hmul : L'.innerSupportFun (northPoleVec m) * ∑ i : Fin m, r i ≤
      L'.innerSupportFun (northPoleVec m) * ((m : ℝ) * r i₁) :=
    mul_le_mul_of_nonneg_left hsum_le hh_pos.le
  rw [mul_sub, ← mul_assoc, ← mul_assoc, hcoef]
  linarith

/-- Smooth rational upper-barrier inequality `ψ(y, w) ≤ bcdW(gnomonicSphere y)` for all `y : E m`
and `w ≠ 0`. -/
private lemma psi_le_bcdW {m : ℕ} {L : ConvexBody (E (m + 1))}
    (hL_int : HasOriginInInterior L) (hL : L.IsC2Plus) (α : ℝ)
    (y w : E m) (hw : w ≠ 0) :
    let u := gnomonicSupportFn L (LinearIsometryEquiv.refl ℝ (E (m + 1)))
    let e : Fin m → E m := fun i => EuclideanSpace.single i 1
    let Gw : E m := w + ⟪y, w⟫ • y
    0 < ⟪Gw, w⟫ ∧
    u y * (fderiv ℝ (fderiv ℝ u) y Gw Gw / ⟪Gw, w⟫) -
      ((m : ℝ) * α - 1) / (2 * (m : ℝ) * α) *
        (∑ k : Fin m, (fderiv ℝ u y (e k)) ^ 2 +
          (u y - ∑ k : Fin m, y k * fderiv ℝ u y (e k)) ^ 2) ≤
      bcdW m α L.innerSupportFun (gnomonicSphere y).1 := by
  intro u e Gw
  set z := gnomonicLift y
  set x := (gnomonicSphere y).1
  have hz_ne : z ≠ 0 := gnomonicLift_ne_zero y
  have hx_ne : x ≠ 0 := norm_pos_iff.mp (by rw [mem_sphere_zero_iff_norm.mp (gnomonicSphere y).2]; exact one_pos)
  have hρ_pos : 0 < ‖z‖ := norm_gnomonicLift_pos y
  have hz_eq : z = ‖z‖ • x := by
    dsimp only [x, gnomonicSphere]; rw [smul_smul, mul_inv_cancel₀ hρ_pos.ne', one_smul]
  have hh_hom : ∀ v (t : ℝ), 0 ≤ t → L.innerSupportFun (t • v) = t * L.innerSupportFun v :=
    fun v _ ht => L.innerSupportFun_smul_of_nonneg v ht
  have hu_eq : u = fun v => L.innerSupportFun (gnomonicLift v) := funext fun v => by
    dsimp only [u, gnomonicSupportFn]; exact supportFn_eq_innerSupportFun L _
  have hu_cd2 : ContDiff ℝ 2 u := by
    rw [hu_eq, ← contDiffOn_univ]
    exact (ConvexBody.isC2Plus_iff.mp hL).1.comp ((contDiff_gnomonicLift m).of_le (by simp)).contDiffOn fun v _ => gnomonicLift_ne_zero v
  -- Vector `ŵ = (w, -⟪y, w⟫) = (Gw, 0) - ⟪y, w⟫ • z`.
  let wHat : E (m + 1) := gnomonicEmbed m w - ⟪y, w⟫ • northPoleVec m
  have hwHat_norm_sq : ‖wHat‖ ^ 2 = ⟪Gw, w⟫ := by
    dsimp only [wHat, Gw]
    rw [norm_sub_sq_real, (gnomonicEmbed m).norm_map, norm_smul, norm_northPoleVec, mul_one,
      Real.norm_eq_abs, sq_abs, real_inner_smul_right, inner_gnomonicEmbed_northPoleVec,
      inner_add_left, real_inner_self_eq_norm_sq, real_inner_smul_left]
    ring
  have hden_pos : 0 < ⟪Gw, w⟫ := by
    rw [← hwHat_norm_sq]
    have hne : wHat ≠ 0 := fun h0 => hw <| by
      ext j
      have hj := congrArg (fun v : E (m + 1) => v j.castSucc) h0
      simpa [wHat, northPoleVec, Fin.castSucc_ne_last] using hj
    exact sq_pos_of_pos (norm_pos_iff.mpr hne)
  have hwHat_split : wHat = gnomonicEmbed m Gw - ⟪y, w⟫ • z := by
    dsimp only [wHat, Gw, z, gnomonicLift]
    rw [map_add, map_smul, smul_add]; abel
  -- Relate `⟪D² h(z) wHat, wHat⟫ = fderiv (fderiv u) y Gw Gw`.
  have hgrad_u : ∀ v : E m, ∇ u v = gnomonicProj m (∇ L.innerSupportFun (gnomonicLift v)) := fun v => by
    have hd := ((ConvexBody.isC2Plus_iff.mp hL).1.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds
      (gnomonicLift_ne_zero v))).differentiableAt (by norm_num)
    have hfd : HasFDerivAt u ((fderiv ℝ L.innerSupportFun (gnomonicLift v)).comp
        (gnomonicEmbed m).toContinuousLinearMap) v := by
      rw [hu_eq]; exact hd.hasFDerivAt.comp v (hasFDerivAt_gnomonicLift v)
    have hgr : HasGradientAt u (gnomonicProj m (∇ L.innerSupportFun (gnomonicLift v))) v := by
      rw [hasGradientAt_iff_hasFDerivAt]
      convert hfd using 1; ext q
      simp only [toDual_apply_apply, ContinuousLinearMap.comp_apply,
        LinearIsometry.coe_toContinuousLinearMap, ← inner_gnomonicEmbed_right]
      rw [hd.hasGradientAt.hasFDerivAt.fderiv]; rfl
    exact hgr.gradient
  have hhess_u : fderiv ℝ (∇ u) y =
      (gnomonicProj m).toContinuousLinearMap.comp
        ((fderiv ℝ (∇ L.innerSupportFun) z).comp (gnomonicEmbed m).toContinuousLinearMap) := by
    have hgr_diff : DifferentiableAt ℝ (∇ L.innerSupportFun) z := by
      have h1 : ContDiffOn ℝ 1 (∇ L.innerSupportFun) ({0}ᶜ : Set (E (m + 1))) :=
        (toDual ℝ (E (m + 1))).symm.contDiff.comp_contDiffOn
          ((ConvexBody.isC2Plus_iff.mp hL).1.fderiv_of_isOpen isClosed_singleton.isOpen_compl le_rfl)
      exact (h1.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hz_ne)).differentiableAt one_ne_zero
    rw [show ∇ u = fun v => gnomonicProj m (∇ L.innerSupportFun (gnomonicLift v)) from funext hgrad_u]
    exact ((gnomonicProj m).toContinuousLinearMap.hasFDerivAt.comp y
      (hgr_diff.hasFDerivAt.comp y (hasFDerivAt_gnomonicLift y))).fderiv
  have hquad_z : ⟪fderiv ℝ (∇ L.innerSupportFun) z wHat, wHat⟫ = fderiv ℝ (fderiv ℝ u) y Gw Gw := by
    have hkill := ConvexBody.fderiv_gradient_self (ConvexBody.isC2Plus_iff.mp hL).1 hh_hom hz_ne
    have hsymm := ConvexBody.inner_fderiv_gradient_symm (ConvexBody.isC2Plus_iff.mp hL).1 hz_ne
    conv_lhs => rw [hwHat_split]
    rw [map_sub, map_smul, hkill, smul_zero, sub_zero, inner_sub_right, real_inner_smul_right]
    have hz0 : ⟪fderiv ℝ (∇ L.innerSupportFun) z (gnomonicEmbed m Gw), z⟫ = 0 := by
      rw [hsymm, hkill, inner_zero_right]
    rw [hz0, mul_zero, sub_zero, ← TauCeti.inner_hessianOperator_left, ← TauCeti.fderiv_gradient, hhess_u]
    simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
      LinearIsometry.coe_toContinuousLinearMap, ← inner_gnomonicEmbed_right]
  -- Scale from `z = ‖z‖ • x` to `x`: `u y * (⟪D² u y Gw, Gw⟫ / ⟪Gw, w⟫) = h x * (⟪D² h x wHat, wHat⟫ / ‖wHat‖²) ≤ h x * ‖D² h x‖`!
  have hfirst_le : u y * (fderiv ℝ (fderiv ℝ u) y Gw Gw / ⟪Gw, w⟫) ≤
      L.innerSupportFun x * ‖fderiv ℝ (∇ L.innerSupportFun) x‖ := by
    have hhz : u y = ‖z‖ * L.innerSupportFun x := by
      conv_lhs => rw [hu_eq]
      change L.innerSupportFun z = ‖z‖ * L.innerSupportFun x
      conv_lhs => rw [hz_eq]
      exact hh_hom x ‖z‖ hρ_pos.le
    have hH_scale : fderiv ℝ (∇ L.innerSupportFun) z =
        ‖z‖⁻¹ • fderiv ℝ (∇ L.innerSupportFun) x := by
      conv_lhs => rw [hz_eq]
      exact ConvexBody.fderiv_gradient_smul_of_pos (ConvexBody.isC2Plus_iff.mp hL).1 hh_hom hx_ne hρ_pos
    have hLHS_eq : u y * (fderiv ℝ (fderiv ℝ u) y Gw Gw / ⟪Gw, w⟫) =
        L.innerSupportFun x * (⟪fderiv ℝ (∇ L.innerSupportFun) x wHat, wHat⟫ / ‖wHat‖ ^ 2) := by
      rw [← hquad_z, hH_scale, hhz, hwHat_norm_sq]
      simp only [smul_apply, real_inner_smul_left]
      field_simp [hρ_pos.ne', hden_pos.ne']
    rw [hLHS_eq]
    have hhx_pos : 0 < L.innerSupportFun x := by
      rw [← supportFn_eq_innerSupportFun]
      exact supportOnSphere_pos_of_hasOriginInInterior hL_int (gnomonicSphere y)
    refine mul_le_mul_of_nonneg_left ?_ hhx_pos.le
    rw [div_le_iff₀ (by rwa [hwHat_norm_sq])]
    calc ⟪fderiv ℝ (∇ L.innerSupportFun) x wHat, wHat⟫
        ≤ ‖fderiv ℝ (∇ L.innerSupportFun) x wHat‖ * ‖wHat‖ := real_inner_le_norm _ _
      _ ≤ (‖fderiv ℝ (∇ L.innerSupportFun) x‖ * ‖wHat‖) * ‖wHat‖ :=
          mul_le_mul_of_nonneg_right ((fderiv ℝ (∇ L.innerSupportFun) x).le_opNorm wHat) (norm_nonneg _)
      _ = ‖fderiv ℝ (∇ L.innerSupportFun) x‖ * ‖wHat‖ ^ 2 := by ring
  -- Gradient norm squared `‖∇ h x‖² = ‖∇ h z‖² = ∑ (u_k)² + (u - ∑ y_k u_k)²`!
  have hgrad_norm_sq : ‖∇ L.innerSupportFun x‖ ^ 2 =
      ∑ k : Fin m, (fderiv ℝ u y (e k)) ^ 2 + (u y - ∑ k : Fin m, y k * fderiv ℝ u y (e k)) ^ 2 := by
    have hgz : ∇ L.innerSupportFun z = ∇ L.innerSupportFun x := by
      rw [hz_eq]; exact ConvexBody.gradient_smul_of_pos (ConvexBody.isC2Plus_iff.mp hL).1 hh_hom hx_ne hρ_pos
    rw [← hgz, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
    simp only [Real.norm_eq_abs, sq_abs]
    have hgc : ∀ k : Fin m, (∇ L.innerSupportFun z) k.castSucc = fderiv ℝ u y (e k) := fun k => by
      have hd := (hu_cd2.differentiable (by norm_num) y).hasGradientAt.hasFDerivAt.fderiv
      rw [hd, toDual_apply_apply, hgrad_u y]
      change _ = ⟪gnomonicProj m (∇ L.innerSupportFun z), EuclideanSpace.single k (1 : ℝ)⟫
      rw [EuclideanSpace.inner_single_right, one_mul]; rfl
    have hgl : (∇ L.innerSupportFun z) (Fin.last m) = u y - ∑ k : Fin m, y k * fderiv ℝ u y (e k) := by
      have heuler := ConvexBody.inner_gradient_self_eq (ConvexBody.isC2Plus_iff.mp hL).1 hh_hom hz_ne
      rw [show L.innerSupportFun z = u y from (congrFun hu_eq y).symm, PiLp.inner_apply,
        Fin.sum_univ_castSucc] at heuler
      simp only [RCLike.inner_apply, conj_trivial] at heuler
      have h1 : ∑ k : Fin m, z k.castSucc * (∇ L.innerSupportFun z) k.castSucc =
          ∑ k : Fin m, y k * fderiv ℝ u y (e k) :=
        Finset.sum_congr rfl fun k _ => by rw [gnomonicLift_apply_castSucc, hgc k]
      have h2 : z (Fin.last m) = 1 := gnomonicLift_apply_last y
      rw [h1, h2, one_mul] at heuler; linarith
    rw [hgl]
    congr 1; exact Finset.sum_congr rfl fun k _ => by rw [hgc k]
  refine ⟨hden_pos, ?_⟩
  rw [bcdW, hgrad_norm_sq]; linarith

/-- 1st and 2nd derivatives at `s = 0` of `s ↦ ψ(s • e k, w₀ + s • a)` along a line in a
diagonalized chart (`D² u(0) = diag(r)`), where `‖w₀‖ = 1` lies in the `r i₁`-eigenspace and `a` is
orthogonal to the `r i₁`-eigenspace. -/
private lemma psi_line_derivs_at_zero {m : ℕ} {L : ConvexBody (E (m + 1))}
    (hL_int : HasOriginInInterior L) (hL_sm : L.IsSmoothStrictlyConvex) (α : ℝ)
    {r : Fin m → ℝ} (hr : ∀ i, 0 < r i)
    (hdiag : ∀ i : Fin m,
      fderiv ℝ (∇ (gnomonicSupportFn L (LinearIsometryEquiv.refl ℝ (E (m + 1))))) 0
        (EuclideanSpace.single i 1) = r i • EuclideanSpace.single i 1)
    {i₁ : Fin m} (hi₁ : ∀ i : Fin m, r i ≤ r i₁)
    (hmaxW : ∀ x : Sphere (m + 1), bcdW m α L.innerSupportFun x.1 ≤ bcdW m α L.innerSupportFun (northPoleVec m))
    (k : Fin m) (w₀ a : E m) (hw₀_norm : ‖w₀‖ = 1)
    (hw₀_eig : ∀ i : Fin m, w₀ i ≠ 0 → r i = r i₁)
    (ha_orth : ∀ i : Fin m, r i = r i₁ → a i = 0) :
    let u := gnomonicSupportFn L (LinearIsometryEquiv.refl ℝ (E (m + 1)))
    let e : Fin m → E m := fun i => EuclideanSpace.single i 1
    let u1 : Fin m → ℝ := fun i => fderiv ℝ u 0 (e i)
    let u3 : Fin m → Fin m → Fin m → ℝ := fun i j k =>
      fderiv ℝ (fun y => fderiv ℝ (fderiv ℝ u) y (e i) (e j)) 0 (e k)
    let u4 : Fin m → Fin m → Fin m → Fin m → ℝ := fun i j k l =>
      fderiv ℝ (fun y => fderiv ℝ (fun z => fderiv ℝ (fderiv ℝ u) z (e i) (e j)) y (e k)) 0 (e l)
    (u1 k * r i₁ + u 0 * ∑ i : Fin m, ∑ j : Fin m, w₀ i * w₀ j * u3 i j k -
      ((m : ℝ) * α - 1) / ((m : ℝ) * α) * (r k * u1 k) = 0) ∧
    (w₀ = e i₁ →
      r k * r i₁ + 2 * u1 k * u3 i₁ i₁ k +
      u 0 * (u4 i₁ i₁ k k + (if k = i₁ then 2 * r i₁ else 0) +
        4 * ∑ l : Fin m, a l * u3 i₁ l k + 2 * ∑ l : Fin m, (a l) ^ 2 * (r l - r i₁)) -
      ((m : ℝ) * α - 1) / ((m : ℝ) * α) *
        (r k ^ 2 + ∑ j : Fin m, u1 j * u3 j k k - u 0 * r k) ≤ 0) := by
  intro u e u1 u3 u4
  have hu_eq : u = fun y => L.innerSupportFun (gnomonicLift y) := funext fun y => by
    dsimp only [u, gnomonicSupportFn]; exact supportFn_eq_innerSupportFun L _
  have hu_cd : ContDiff ℝ ∞ u := by
    rw [hu_eq, ← contDiffOn_univ]
    exact hL_sm.contDiffOn.comp (contDiff_gnomonicLift m).contDiffOn fun y _ => gnomonicLift_ne_zero y
  have hH0 : ∀ i j : Fin m, fderiv ℝ (fderiv ℝ u) 0 (e i) (e j) = if i = j then r i else 0 := fun i j => by
    rw [← TauCeti.inner_hessianOperator_left, ← TauCeti.fderiv_gradient]
    dsimp only [u, e]
    rw [hdiag i, real_inner_smul_left, EuclideanSpace.inner_single_left, starRingEnd_apply, star_one, one_mul]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hH_symm : ∀ (y : E m) (i j : Fin m),
      fderiv ℝ (fderiv ℝ u) y (e i) (e j) = fderiv ℝ (fderiv ℝ u) y (e j) (e i) := fun y i j =>
    (hu_cd.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).contDiffAt.isSymmSndFDerivAt (by norm_num) (e i) (e j)
  have hwa_orth : ⟪w₀, a⟫ = 0 := by
    rw [PiLp.inner_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hw0 : w₀ i = 0
    · simp [hw0]
    · simp [ha_orth i (hw₀_eig i hw0)]
  -- Define 1D coordinate functions along `γ(s) = s • e k`, `w(s) = w₀ + s • a`.
  let γ : ℝ → E m := fun s => s • e k
  let w : ℝ → E m := fun s => w₀ + s • a
  let Gw : ℝ → E m := fun s => w s + ⟪γ s, w s⟫ • γ s
  let f_u : ℝ → ℝ := fun s => u (γ s)
  let f_u1 : Fin m → ℝ → ℝ := fun j s => fderiv ℝ u (γ s) (e j)
  let f_u2 : Fin m → Fin m → ℝ → ℝ := fun i j s => fderiv ℝ (fderiv ℝ u) (γ s) (e i) (e j)
  let f_u3 : Fin m → Fin m → ℝ → ℝ := fun i j s =>
    fderiv ℝ (fun y => fderiv ℝ (fderiv ℝ u) y (e i) (e j)) (γ s) (e k)
  let cG : Fin m → ℝ → ℝ := fun i s => w₀ i + s * a i + (if i = k then s ^ 2 * (w₀ k + s * a k) else 0)
  let cG' : Fin m → ℝ → ℝ := fun i s => a i + (if i = k then 2 * s * w₀ k + 3 * s ^ 2 * a k else 0)
  let num : ℝ → ℝ := fun s => ∑ i : Fin m, ∑ j : Fin m, cG i s * cG j s * f_u2 i j s
  let den : ℝ → ℝ := fun s => 1 + s ^ 2 * ‖a‖ ^ 2 + s ^ 2 * (w₀ k + s * a k) ^ 2
  let B : ℝ → ℝ := fun s => (∑ j : Fin m, (f_u1 j s) ^ 2) + (f_u s - s * f_u1 k s) ^ 2
  let g : ℝ → ℝ := fun s => f_u s * (num s / den s) - ((m : ℝ) * α - 1) / (2 * (m : ℝ) * α) * B s
  -- Verify `cG i s = Gw s i`, `num s = D² u (γ s) (Gw s) (Gw s)`, `den s = ⟪Gw s, w s⟫ ≥ 1 > 0`, and `g s ≤ g 0`!
  have hcG_eq : ∀ i s, Gw s i = cG i s := fun i s => by
    have hin : ⟪γ s, w s⟫ = s * (w₀ k + s * a k) := by
      dsimp only [γ, w, e]
      rw [real_inner_smul_left, EuclideanSpace.inner_single_left, starRingEnd_apply, star_one, one_mul]
      simp
    dsimp only [Gw, w, cG, γ, e]
    rw [hin]
    by_cases hik : i = k
    · simp [hik]; ring
    · simp [hik]
  have hden_eq : ∀ s, ⟪Gw s, w s⟫ = den s := fun s => by
    have hwn : ‖w s‖ ^ 2 = 1 + s ^ 2 * ‖a‖ ^ 2 := by
      dsimp only [w]
      rw [norm_add_sq_real, hw₀_norm, one_pow, real_inner_smul_right, hwa_orth, mul_zero,
        mul_zero, add_zero, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hin : ⟪γ s, w s⟫ = s * (w₀ k + s * a k) := by
      dsimp only [γ, w, e]
      rw [real_inner_smul_left, EuclideanSpace.inner_single_left, starRingEnd_apply, star_one, one_mul]; simp
    dsimp only [Gw, den]
    rw [inner_add_left, real_inner_self_eq_norm_sq, hwn, real_inner_smul_left, hin]; ring
  have hden_pos : ∀ s, 0 < den s := fun s => by dsimp only [den]; positivity
  have hnum_eq : ∀ s, fderiv ℝ (fderiv ℝ u) (γ s) (Gw s) (Gw s) = num s := fun s => by
    have hexp : Gw s = ∑ i : Fin m, cG i s • e i := by ext j; rw [hcG_eq j s]; simp [e, Pi.single_apply]
    conv_lhs => rw [hexp]
    simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
    dsimp only [num, f_u2]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [clm_smul_apply, smul_eq_mul, hH_symm (γ s) j i]; ring
  have hw_ne : ∀ s, w s ≠ 0 := fun s h0 => by
    have h1 : ‖w s‖ ^ 2 = 1 + s ^ 2 * ‖a‖ ^ 2 := by
      dsimp only [w]
      rw [norm_add_sq_real, hw₀_norm, one_pow, real_inner_smul_right, hwa_orth, mul_zero,
        mul_zero, add_zero, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [h0, norm_zero, zero_pow two_ne_zero] at h1
    nlinarith [sq_nonneg s, sq_nonneg ‖a‖]
  have hg_le_W : ∀ s, g s ≤ bcdW m α L.innerSupportFun (northPoleVec m) := fun s => by
    have hpsi := (psi_le_bcdW hL_int hL_sm.isC2Plus α (γ s) (w s) (hw_ne s)).2
    have hlin : ∑ j : Fin m, (γ s) j * f_u1 j s = s * f_u1 k s := by
      have hc : ∀ j : Fin m, (γ s) j = if j = k then s else 0 := fun j => by simp [γ, e]
      simp_rw [hc]; simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hg_eq : g s = u (γ s) * (fderiv ℝ (fderiv ℝ u) (γ s) (Gw s) (Gw s) / ⟪Gw s, w s⟫) -
        ((m : ℝ) * α - 1) / (2 * (m : ℝ) * α) *
          (∑ j : Fin m, (fderiv ℝ u (γ s) (e j)) ^ 2 +
            (u (γ s) - ∑ j : Fin m, (γ s) j * fderiv ℝ u (γ s) (e j)) ^ 2) := by
      dsimp only [g, B, f_u]; rw [hnum_eq s, hden_eq s, hlin]
    rw [hg_eq]
    exact hpsi.trans (hmaxW (gnomonicSphere (γ s)))
  have hg0_eq : g 0 = bcdW m α L.innerSupportFun (northPoleVec m) := by
    have hnum0 : num 0 = r i₁ := by
      dsimp only [num, cG, f_u2, γ]
      simp only [zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        ite_self, zero_smul]
      have hterm : ∀ i : Fin m, ∑ j : Fin m, w₀ i * w₀ j * fderiv ℝ (fderiv ℝ u) 0 (e i) (e j) =
          r i₁ * (w₀ i) ^ 2 := fun i => by
        simp_rw [hH0 i]
        simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        by_cases h0 : w₀ i = 0
        · simp [h0]
        · rw [hw₀_eig i h0]; ring
      simp_rw [hterm, ← Finset.mul_sum]
      have hsum_w0 : ∑ i : Fin m, (w₀ i) ^ 2 = 1 := by
        have := EuclideanSpace.norm_sq_eq w₀
        rw [hw₀_norm, one_pow] at this
        simpa [Real.norm_eq_abs, sq_abs] using this.symm
      rw [hsum_w0, mul_one]
    have hden0 : den 0 = 1 := by simp [den]
    have hnormW := opNorm_hessian_eq_max_diag hL_sm.isC2Plus hr hdiag hi₁
    have hgrad_sq0 : ‖∇ L.innerSupportFun (northPoleVec m)‖ ^ 2 = B 0 := by
      have h1 := bcdZ_gnomonicLift_eq hL_sm.isC2Plus α (0 : E m)
      have hgn0 : gnomonicLift (0 : E m) = northPoleVec m := by simp [gnomonicLift]
      -- Compute directly via `psi_le_bcdW`'s `hgrad_norm_sq` or direct coordinates!
      have hu_np : L.innerSupportFun (northPoleVec m) = u 0 := by
        rw [hu_eq]; dsimp only; rw [hgn0]
      have hnp_ne : northPoleVec m ≠ 0 := norm_pos_iff.mp (by rw [norm_northPoleVec]; exact one_pos)
      have hh_hom : ∀ v (t : ℝ), 0 ≤ t → L.innerSupportFun (t • v) = t * L.innerSupportFun v :=
        fun v _ ht => L.innerSupportFun_smul_of_nonneg v ht
      have hgrad_u0 : ∇ u 0 = gnomonicProj m (∇ L.innerSupportFun (northPoleVec m)) := by
        have hd := ((ConvexBody.isC2Plus_iff.mp hL_sm.isC2Plus).1.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hnp_ne)).differentiableAt (by norm_num)
        have hfd : HasFDerivAt u ((fderiv ℝ L.innerSupportFun (northPoleVec m)).comp
            (gnomonicEmbed m).toContinuousLinearMap) 0 := by
          rw [hu_eq]
          have hd0 : HasFDerivAt L.innerSupportFun (fderiv ℝ L.innerSupportFun (northPoleVec m))
              (gnomonicLift (0 : E m)) := by simpa [gnomonicLift] using hd.hasFDerivAt
          exact hd0.comp (0 : E m) (hasFDerivAt_gnomonicLift 0)
        have hgr : HasGradientAt u (gnomonicProj m (∇ L.innerSupportFun (northPoleVec m))) 0 := by
          rw [hasGradientAt_iff_hasFDerivAt]
          convert hfd using 1; ext q
          simp only [toDual_apply_apply, ContinuousLinearMap.comp_apply,
            LinearIsometry.coe_toContinuousLinearMap, ← inner_gnomonicEmbed_right]
          rw [hd.hasGradientAt.hasFDerivAt.fderiv]; rfl
        exact hgr.gradient
      have hgc : ∀ j : Fin m, (∇ L.innerSupportFun (northPoleVec m)) j.castSucc = u1 j := fun j => by
        have hd := (hu_cd.differentiable (by simp) 0).hasGradientAt.hasFDerivAt.fderiv
        dsimp only [u1]; rw [hd, toDual_apply_apply, hgrad_u0]
        change _ = ⟪gnomonicProj m (∇ L.innerSupportFun (northPoleVec m)), EuclideanSpace.single j (1 : ℝ)⟫
        rw [EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial, one_mul]; rfl
      have hgl : (∇ L.innerSupportFun (northPoleVec m)) (Fin.last m) = u 0 := by
        have he := ConvexBody.inner_gradient_self_eq (ConvexBody.isC2Plus_iff.mp hL_sm.isC2Plus).1 hh_hom hnp_ne
        rw [hu_np] at he
        change ⟪∇ L.innerSupportFun (northPoleVec m), EuclideanSpace.single (Fin.last m) (1 : ℝ)⟫ = u 0 at he
        rw [EuclideanSpace.inner_single_right] at he
        simpa using he
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
      simp only [Real.norm_eq_abs, sq_abs, hgl, B, f_u1, f_u, γ, zero_smul, zero_mul, sub_zero]
      congr 1; exact Finset.sum_congr rfl fun j _ => by rw [hgc j]
    have hu0_eq : f_u 0 = L.innerSupportFun (northPoleVec m) := by
      dsimp only [f_u, γ]; rw [zero_smul, hu_eq]; simp [gnomonicLift]
    rw [bcdW, hnormW, hgrad_sq0]
    dsimp only [g]; rw [hu0_eq, hnum0, hden0, div_one]
  have hg_max : ∀ s, g s ≤ g 0 := fun s => by rw [hg0_eq]; exact hg_le_W s
  -- Compute explicit 1st derivative `g'` everywhere and 2nd derivative `g''` at `0`!
  have hγ_d : ∀ s, HasDerivAt γ (e k) s := fun s =>
    ((hasDerivAt_id' s).smul_const (e k)).congr_deriv (one_smul _ _)
  have hfu_d : ∀ s, HasDerivAt f_u (f_u1 k s) s := fun s =>
    (hu_cd.differentiable (by simp) (γ s)).hasFDerivAt.comp_hasDerivAt s (hγ_d s)
  have hfu1_d : ∀ j s, HasDerivAt (f_u1 j) (f_u2 k j s) s := fun j s => by
    have hfd_u : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) (γ s)) (γ s) :=
      ((hu_cd.fderiv_right (m := ∞) (by simp)).differentiable (by simp) (γ s)).hasFDerivAt
    exact ((ContinuousLinearMap.apply ℝ ℝ (e j)).hasFDerivAt.comp (γ s) hfd_u).comp_hasDerivAt s (hγ_d s)
  have hfu2_d : ∀ i j s, HasDerivAt (f_u2 i j) (f_u3 i j s) s := fun i j s => by
    have hcd : ContDiff ℝ ∞ (fun y => fderiv ℝ (fderiv ℝ u) y (e i) (e j)) :=
      (ContinuousLinearMap.apply ℝ ℝ (e j)).contDiff.comp <|
        (ContinuousLinearMap.apply ℝ (E m →L[ℝ] ℝ) (e i)).contDiff.comp <|
          (hu_cd.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)
    exact (hcd.differentiable (by simp) (γ s)).hasFDerivAt.comp_hasDerivAt s (hγ_d s)
  have hfu3_d0 : ∀ i j, HasDerivAt (f_u3 i j) (u4 i j k k) 0 := fun i j => by
    have hcd : ContDiff ℝ ∞ (fun y => fderiv ℝ (fun z => fderiv ℝ (fderiv ℝ u) z (e i) (e j)) y (e k)) :=
      (ContinuousLinearMap.apply ℝ ℝ (e k)).contDiff.comp <|
        ((ContinuousLinearMap.apply ℝ ℝ (e j)).contDiff.comp <|
          (ContinuousLinearMap.apply ℝ (E m →L[ℝ] ℝ) (e i)).contDiff.comp <|
            (hu_cd.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)
    have hd0 : HasFDerivAt (fun y => fderiv ℝ (fun z => fderiv ℝ (fderiv ℝ u) z (e i) (e j)) y (e k))
        (fderiv ℝ (fun y => fderiv ℝ (fun z => fderiv ℝ (fderiv ℝ u) z (e i) (e j)) y (e k)) 0) (γ 0) := by
      simpa [γ] using (hcd.differentiable (by simp) 0).hasFDerivAt
    exact hd0.comp_hasDerivAt 0 (hγ_d 0)
  have hcG_d : ∀ i s, HasDerivAt (cG i) (cG' i s) s := fun i s => by
    have h1 : HasDerivAt (fun t : ℝ => w₀ i + t * a i) (a i) s := by
      have hm := (hasDerivAt_id' s).mul_const (a i)
      exact ((hasDerivAt_const s (w₀ i)).add hm).congr_deriv (by ring)
    by_cases hik : i = k
    · have h2 : HasDerivAt (fun t : ℝ => t ^ 2 * (w₀ k + t * a k))
          (2 * s * w₀ k + 3 * s ^ 2 * a k) s := by
        have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * s) s :=
          (hasDerivAt_pow 2 s).congr_deriv (by ring)
        have hlin : HasDerivAt (fun t : ℝ => w₀ k + t * a k) (a k) s :=
          ((hasDerivAt_const s (w₀ k)).add ((hasDerivAt_id' s).mul_const (a k))).congr_deriv (by ring)
        exact (hsq.mul hlin).congr_deriv (by ring)
      have h12 : HasDerivAt (fun t : ℝ => w₀ i + t * a i + t ^ 2 * (w₀ k + t * a k))
          (a i + (2 * s * w₀ k + 3 * s ^ 2 * a k)) s := h1.add h2
      simpa [cG, cG', hik] using h12
    · simpa [cG, cG', hik] using h1
  have hcG'_d0 : ∀ i, HasDerivAt (cG' i) (if i = k then 2 * w₀ k else 0) 0 := fun i => by
    by_cases hik : i = k
    · have h1 : HasDerivAt (fun t : ℝ => a i + (2 * t * w₀ k + 3 * t ^ 2 * a k)) (2 * w₀ k) 0 := by
        have hl : HasDerivAt (fun t : ℝ => 2 * t * w₀ k) (2 * w₀ k) 0 :=
          (((hasDerivAt_id' (0 : ℝ)).const_mul 2).mul_const (w₀ k)).congr_deriv (by ring)
        have hq : HasDerivAt (fun t : ℝ => 3 * t ^ 2 * a k) 0 0 :=
          ((((hasDerivAt_pow 2 (0 : ℝ)).const_mul 3).mul_const (a k))).congr_deriv (by ring)
        exact ((hasDerivAt_const (0 : ℝ) (a i)).add (hl.add hq)).congr_deriv (by ring)
      simpa [cG', hik] using h1
    · simpa [cG', hik] using hasDerivAt_const (0 : ℝ) (a i)
  let num' : ℝ → ℝ := fun s =>
    ∑ i : Fin m, ∑ j : Fin m,
      ((cG' i s * cG j s + cG i s * cG' j s) * f_u2 i j s + cG i s * cG j s * f_u3 i j s)
  have hnum_d : ∀ s, HasDerivAt num (num' s) s := fun s =>
    hasDerivAt_finset_sum' Finset.univ fun i _ => hasDerivAt_finset_sum' Finset.univ fun j _ =>
      (((hcG_d i s).mul (hcG_d j s)).mul (hfu2_d i j s)).congr_deriv (by dsimp only [Pi.mul_apply])
  let den' : ℝ → ℝ := fun s =>
    2 * s * ‖a‖ ^ 2 + 2 * s * (w₀ k + s * a k) ^ 2 + 2 * s ^ 2 * (w₀ k + s * a k) * a k
  have hden_d : ∀ s, HasDerivAt den (den' s) s := fun s => by
    have h1 : HasDerivAt (fun t : ℝ => 1 + t ^ 2 * ‖a‖ ^ 2) (2 * s * ‖a‖ ^ 2) s :=
      ((hasDerivAt_const s (1 : ℝ)).add ((hasDerivAt_pow 2 s).mul_const _)).congr_deriv (by ring)
    have hlin : HasDerivAt (fun t : ℝ => w₀ k + t * a k) (a k) s :=
      ((hasDerivAt_const s (w₀ k)).add ((hasDerivAt_id' s).mul_const _)).congr_deriv (by ring)
    have hsq2 : HasDerivAt (fun t : ℝ => (w₀ k + t * a k) ^ 2) (2 * (w₀ k + s * a k) * a k) s := by
      rw [show (fun t : ℝ => (w₀ k + t * a k) ^ 2) = fun t => (w₀ k + t * a k) * (w₀ k + t * a k) from
        funext fun t => sq _]
      exact (hlin.mul hlin).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ => t ^ 2 * (w₀ k + t * a k) ^ 2)
        (2 * s * (w₀ k + s * a k) ^ 2 + 2 * s ^ 2 * (w₀ k + s * a k) * a k) s :=
      ((hasDerivAt_pow 2 s).mul hsq2).congr_deriv (by ring)
    exact (h1.add h2).congr_deriv (by dsimp only [den']; ring)
  have hden'_d0 : HasDerivAt den' (2 * ‖a‖ ^ 2 + 2 * (w₀ k) ^ 2) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => 2 * t * ‖a‖ ^ 2) (2 * ‖a‖ ^ 2) 0 :=
      (((hasDerivAt_id' (0 : ℝ)).const_mul 2).mul_const _).congr_deriv (by ring)
    have hlin : HasDerivAt (fun t : ℝ => w₀ k + t * a k) (a k) 0 :=
      ((hasDerivAt_const (0 : ℝ) (w₀ k)).add ((hasDerivAt_id' (0 : ℝ)).mul_const _)).congr_deriv (by ring)
    have hsq2 : HasDerivAt (fun t : ℝ => (w₀ k + t * a k) ^ 2) (2 * w₀ k * a k) 0 := by
      rw [show (fun t : ℝ => (w₀ k + t * a k) ^ 2) = fun t => (w₀ k + t * a k) * (w₀ k + t * a k) from
        funext fun t => sq _]
      exact (hlin.mul hlin).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ => 2 * t * (w₀ k + t * a k) ^ 2) (2 * (w₀ k) ^ 2) 0 :=
      (((hasDerivAt_id' (0 : ℝ)).const_mul 2).mul hsq2).congr_deriv (by ring)
    have h3 : HasDerivAt (fun t : ℝ => 2 * t ^ 2 * (w₀ k + t * a k) * a k) 0 0 :=
      ((((hasDerivAt_pow 2 (0 : ℝ)).const_mul 2).mul hlin).mul_const (a k)).congr_deriv (by ring)
    exact ((h1.add h2).add h3).congr_deriv (by ring)
  let B' : ℝ → ℝ := fun s =>
    (∑ j : Fin m, 2 * f_u1 j s * f_u2 k j s) - 2 * s * (f_u s - s * f_u1 k s) * f_u2 k k s
  have hB_d : ∀ s, HasDerivAt B (B' s) s := fun s => by
    have h1 : HasDerivAt (fun t => ∑ j : Fin m, (f_u1 j t) ^ 2)
        (∑ j : Fin m, 2 * f_u1 j s * f_u2 k j s) s :=
      hasDerivAt_finset_sum' Finset.univ fun j _ => by
        rw [show (fun t => (f_u1 j t) ^ 2) = fun t => f_u1 j t * f_u1 j t from funext fun t => sq _]
        exact ((hfu1_d j s).mul (hfu1_d j s)).congr_deriv (by ring)
    have hin : HasDerivAt (fun t => f_u t - t * f_u1 k t) (-(s * f_u2 k k s)) s :=
      ((hfu_d s).sub ((hasDerivAt_id' s).mul (hfu1_d k s))).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t => (f_u t - t * f_u1 k t) ^ 2)
        (-2 * s * (f_u s - s * f_u1 k s) * f_u2 k k s) s := by
      rw [show (fun t => (f_u t - t * f_u1 k t) ^ 2) =
        fun t => (f_u t - t * f_u1 k t) * (f_u t - t * f_u1 k t) from funext fun t => sq _]
      exact (hin.mul hin).congr_deriv (by ring)
    exact (h1.add h2).congr_deriv (by dsimp only [B']; ring)
  have hB'_d0 : HasDerivAt B'
      (2 * (r k ^ 2 + ∑ j : Fin m, u1 j * u3 j k k - u 0 * r k)) 0 := by
    have h1 : HasDerivAt (fun t => ∑ j : Fin m, 2 * f_u1 j t * f_u2 k j t)
        (∑ j : Fin m, (2 * f_u2 k j 0 * f_u2 k j 0 + 2 * f_u1 j 0 * f_u3 k j 0)) 0 :=
      hasDerivAt_finset_sum' Finset.univ fun j _ => (((hfu1_d j 0).const_mul 2).mul (hfu2_d k j 0)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t => 2 * t * (f_u t - t * f_u1 k t) * f_u2 k k t) (2 * u 0 * r k) 0 := by
      have hin : HasDerivAt (fun t => f_u t - t * f_u1 k t) 0 0 :=
        ((hfu_d 0).sub ((hasDerivAt_id' (0 : ℝ)).mul (hfu1_d k 0))).congr_deriv (by ring)
      refine ((((hasDerivAt_id' (0 : ℝ)).const_mul 2).mul hin).mul (hfu2_d k k 0)).congr_deriv ?_
      have h0 : f_u2 k k 0 = r k := by simpa [f_u2, γ] using hH0 k k
      have hu0 : f_u 0 = u 0 := by simp [f_u, γ]
      dsimp only [Pi.mul_apply]
      rw [h0, hu0]; ring
    refine (h1.sub h2).congr_deriv ?_
    have hsum : ∑ j : Fin m, (2 * f_u2 k j 0 * f_u2 k j 0 + 2 * f_u1 j 0 * f_u3 k j 0) =
        2 * r k ^ 2 + 2 * ∑ j : Fin m, u1 j * u3 j k k := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      · have ht : ∀ j : Fin m, 2 * f_u2 k j 0 * f_u2 k j 0 = if j = k then 2 * r k ^ 2 else 0 := fun j => by
          have hj : f_u2 k j 0 = if k = j then r k else 0 := by simpa [f_u2, γ] using hH0 k j
          rw [hj]; by_cases hjk : j = k
          · subst hjk; simp; ring
          · simp [hjk, Ne.symm hjk]
        simp_rw [ht]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      · refine Finset.sum_congr rfl fun j _ => ?_
        have hsym3 : f_u3 k j 0 = u3 j k k := by
          dsimp only [f_u3, u3, γ]; rw [zero_smul]
          rw [show (fun y => fderiv ℝ (fderiv ℝ u) y (e k) (e j)) =
            fun y => fderiv ℝ (fderiv ℝ u) y (e j) (e k) from funext fun y => hH_symm y k j]
        have h1j : f_u1 j 0 = u1 j := by simp [f_u1, u1, γ]
        rw [hsym3, h1j]; ring
    rw [hsum]; ring
  let q : ℝ → ℝ := fun s => num s / den s
  let q' : ℝ → ℝ := fun s => (num' s * den s - num s * den' s) / (den s) ^ 2
  have hq_d : ∀ s, HasDerivAt q (q' s) s := fun s => (hnum_d s).div (hden_d s) (hden_pos s).ne'
  let g' : ℝ → ℝ := fun s => f_u1 k s * q s + f_u s * q' s - ((m : ℝ) * α - 1) / (2 * (m : ℝ) * α) * B' s
  have hg_d : ∀ s, HasDerivAt g (g' s) s := fun s =>
    (((hfu_d s).mul (hq_d s)).sub ((hB_d s).const_mul _)).congr_deriv (by dsimp only [g'])
  -- Values at `s = 0`!
  have hnum0 : num 0 = r i₁ := by
    dsimp only [num, cG, f_u2, γ]
    simp only [zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, ite_self, zero_smul]
    have ht : ∀ i : Fin m, ∑ j : Fin m, w₀ i * w₀ j * fderiv ℝ (fderiv ℝ u) 0 (e i) (e j) = r i₁ * (w₀ i) ^ 2 := fun i => by
      simp_rw [hH0 i]; simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      by_cases h0 : w₀ i = 0
      · simp [h0]
      · rw [hw₀_eig i h0]; ring
    simp_rw [ht, ← Finset.mul_sum]
    have hs : ∑ i : Fin m, (w₀ i) ^ 2 = 1 := by
      have := EuclideanSpace.norm_sq_eq w₀; rw [hw₀_norm, one_pow] at this
      simpa [Real.norm_eq_abs, sq_abs] using this.symm
    rw [hs, mul_one]
  have hden0 : den 0 = 1 := by simp [den]
  have hden'0 : den' 0 = 0 := by simp [den']
  have hnum'0 : num' 0 = ∑ i : Fin m, ∑ j : Fin m, w₀ i * w₀ j * u3 i j k := by
    dsimp only [num', cG, cG', f_u2, f_u3, γ]
    simp only [zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, ite_self, zero_smul]
    have hvan : ∀ i j : Fin m, (a i * w₀ j + w₀ i * a j) * fderiv ℝ (fderiv ℝ u) 0 (e i) (e j) = 0 := fun i j => by
      rw [hH0 i j]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]
        by_cases h0 : w₀ i = 0
        · simp [h0]
        · simp [ha_orth i (hw₀_eig i h0)]
      · simp [hij]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hvan i j, zero_add]
  have hB'0 : B' 0 = 2 * r k * u1 k := by
    dsimp only [B']; simp only [mul_zero, zero_mul, sub_zero]
    have ht : ∀ j : Fin m, 2 * f_u1 j 0 * f_u2 k j 0 = if j = k then 2 * r k * u1 k else 0 := fun j => by
      have hj : f_u2 k j 0 = if k = j then r k else 0 := by simpa [f_u2, γ] using hH0 k j
      rw [hj]; by_cases hjk : j = k
      · subst hjk; simp [f_u1, u1, γ]; ring
      · simp [hjk, Ne.symm hjk]
    simp_rw [ht]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hg'0_val : g' 0 = u1 k * r i₁ + u 0 * ∑ i : Fin m, ∑ j : Fin m, w₀ i * w₀ j * u3 i j k -
      ((m : ℝ) * α - 1) / ((m : ℝ) * α) * (r k * u1 k) := by
    have hf0 : f_u 0 = u 0 := by simp [f_u, γ]
    have hf1 : f_u1 k 0 = u1 k := by simp [f_u1, u1, γ]
    dsimp only [g', q, q']
    rw [hnum0, hden0, hnum'0, hden'0, hB'0, hf0, hf1]
    ring
  -- Part 1 (`g' 0 = 0`): immediate from `IsLocalMax.hasDerivAt_eq_zero`!
  have h1st : u1 k * r i₁ + u 0 * ∑ i : Fin m, ∑ j : Fin m, w₀ i * w₀ j * u3 i j k -
      ((m : ℝ) * α - 1) / ((m : ℝ) * α) * (r k * u1 k) = 0 := by
    rw [← hg'0_val]
    exact IsLocalMax.hasDerivAt_eq_zero (Filter.Eventually.of_forall hg_max) (hg_d 0)
  refine ⟨h1st, fun hw₀_ei₁ => ?_⟩
  -- Part 2 (`g'' ≤ 0` when `w₀ = e i₁`): compute `HasDerivAt num' num'' 0` and `HasDerivAt g' g'' 0`!
  have hw₀_val : ∀ i : Fin m, w₀ i = if i = i₁ then 1 else 0 := fun i => by
    rw [hw₀_ei₁]; simp [e]
  have hnum'_d0 : HasDerivAt num'
      (u4 i₁ i₁ k k + (if k = i₁ then 4 * r i₁ else 0) +
        4 * ∑ l : Fin m, a l * u3 i₁ l k + 2 * ∑ l : Fin m, (a l) ^ 2 * r l) 0 := by
    have hsum_d : HasDerivAt num'
        (∑ i : Fin m, ∑ j : Fin m,
          ((((if i = k then 2 * w₀ k else 0) * w₀ j + a i * a j) +
            (a i * a j + w₀ i * (if j = k then 2 * w₀ k else 0))) * f_u2 i j 0 +
           2 * (a i * w₀ j + w₀ i * a j) * f_u3 i j 0 +
           w₀ i * w₀ j * u4 i j k k)) 0 := by
      refine hasDerivAt_finset_sum' Finset.univ fun i _ => hasDerivAt_finset_sum' Finset.univ fun j _ => ?_
      have hpa := (((hcG'_d0 i).mul (hcG_d j 0)).add ((hcG_d i 0).mul (hcG'_d0 j))).mul (hfu2_d i j 0)
      have hpb := ((hcG_d i 0).mul (hcG_d j 0)).mul (hfu3_d0 i j)
      refine (hpa.add hpb).congr_deriv ?_
      have hci0 : cG i 0 = w₀ i := by simp [cG]
      have hcj0 : cG j 0 = w₀ j := by simp [cG]
      have hci'0 : cG' i 0 = a i := by simp [cG']
      have hcj'0 : cG' j 0 = a j := by simp [cG']
      dsimp only [Pi.mul_apply, Pi.add_apply]
      rw [hci0, hcj0, hci'0, hcj'0]; ring
    refine hsum_d.congr_deriv ?_
    -- Simplify the double sum using `w₀ i = δ_{i, i₁}` and `f_u2 i j 0 = δ_{ij} r i`!
    have hsplit : ∀ i j : Fin m,
        ((((if i = k then 2 * w₀ k else 0) * w₀ j + a i * a j) +
          (a i * a j + w₀ i * (if j = k then 2 * w₀ k else 0))) * f_u2 i j 0 +
         2 * (a i * w₀ j + w₀ i * a j) * f_u3 i j 0 +
         w₀ i * w₀ j * u4 i j k k) =
        (((if i = k then 2 * w₀ k else 0) * w₀ j + w₀ i * (if j = k then 2 * w₀ k else 0)) * f_u2 i j 0) +
        (2 * a i * a j * f_u2 i j 0) +
        (2 * a i * w₀ j * f_u3 i j 0 + 2 * w₀ i * a j * f_u3 i j 0) +
        (w₀ i * w₀ j * u4 i j k k) := fun i j => by ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hf20 : ∀ i j : Fin m, f_u2 i j 0 = if i = j then r i else 0 := fun i j => by
      simpa [f_u2, γ] using hH0 i j
    have hf30 : ∀ i j : Fin m, f_u3 i j 0 = u3 i j k := fun i j => by simp [f_u3, u3, γ]
    -- Piece 1: `if k = i₁ then 4 * r i₁ else 0`
    have hp1 : ∑ i : Fin m, ∑ j : Fin m,
        ((if i = k then 2 * w₀ k else 0) * w₀ j + w₀ i * (if j = k then 2 * w₀ k else 0)) * f_u2 i j 0 =
        if k = i₁ then 4 * r i₁ else 0 := by
      simp_rw [hf20]
      have h1 : ∀ i : Fin m, ∑ j : Fin m,
          ((if i = k then 2 * w₀ k else 0) * w₀ j + w₀ i * (if j = k then 2 * w₀ k else 0)) *
            (if i = j then r i else 0) =
          ((if i = k then 2 * w₀ k else 0) * w₀ i + w₀ i * (if i = k then 2 * w₀ k else 0)) * r i := fun i => by
        simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      simp_rw [h1]
      have h2 : ∀ i : Fin m,
          ((if i = k then 2 * w₀ k else 0) * w₀ i + w₀ i * (if i = k then 2 * w₀ k else 0)) * r i =
          if i = k then 4 * (w₀ k) ^ 2 * r k else 0 := fun i => by
        by_cases hik : i = k
        · subst hik; simp only [↓reduceIte]; ring
        · simp [hik]
      simp_rw [h2]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hw₀_val k]
      by_cases hki : k = i₁ <;> simp [hki]
    -- Piece 2: `2 * ∑ l, (a l)^2 * r l`
    have hp2 : ∑ i : Fin m, ∑ j : Fin m, 2 * a i * a j * f_u2 i j 0 =
        2 * ∑ l : Fin m, (a l) ^ 2 * r l := by
      simp_rw [hf20, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; ring
    -- Piece 3a & 3b: `2 * ∑ l, a l * u3 i₁ l k` each
    have hp3a : ∑ i : Fin m, ∑ j : Fin m, 2 * a i * w₀ j * f_u3 i j 0 =
        2 * ∑ l : Fin m, a l * u3 i₁ l k := by
      simp_rw [hf30, hw₀_val]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hs : u3 l i₁ k = u3 i₁ l k := by
        dsimp only [u3]
        rw [show (fun y => fderiv ℝ (fderiv ℝ u) y (e l) (e i₁)) =
          fun y => fderiv ℝ (fderiv ℝ u) y (e i₁) (e l) from funext fun y => hH_symm y l i₁]
      rw [hs]; ring
    have hp3b : ∑ i : Fin m, ∑ j : Fin m, 2 * w₀ i * a j * f_u3 i j 0 =
        2 * ∑ l : Fin m, a l * u3 i₁ l k := by
      simp_rw [hf30, hw₀_val]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
    -- Piece 4: `u4 i₁ i₁ k k`
    have hp4 : ∑ i : Fin m, ∑ j : Fin m, w₀ i * w₀ j * u4 i j k k = u4 i₁ i₁ k k := by
      simp_rw [hw₀_val]
      simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hp1, hp2, hp3a, hp3b, hp4]; ring
  -- Combine into `HasDerivAt q' q'' 0` and `HasDerivAt g' g'' 0`!
  have hq'_d0 : HasDerivAt q'
      (u4 i₁ i₁ k k + (if k = i₁ then 2 * r i₁ else 0) +
        4 * ∑ l : Fin m, a l * u3 i₁ l k + 2 * ∑ l : Fin m, (a l) ^ 2 * (r l - r i₁)) 0 := by
    have htop := ((hnum'_d0.mul (hden_d 0)).sub ((hnum_d 0).mul hden'_d0))
    have hbot : HasDerivAt (fun t : ℝ => (den t) ^ 2) 0 0 := by
      rw [show (fun t : ℝ => (den t) ^ 2) = fun t => den t * den t from funext fun t => sq _]
      refine ((hden_d 0).mul (hden_d 0)).congr_deriv ?_; rw [hden'0]; ring
    refine (htop.div hbot (by rw [hden0]; norm_num)).congr_deriv ?_
    rw [hnum0, hden0, hden'0, hw₀_val k]
    have ha_norm_sq : ‖a‖ ^ 2 = ∑ l : Fin m, (a l) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
    have hsub_sum : ∑ l : Fin m, (a l) ^ 2 * (r l - r i₁) =
        (∑ l : Fin m, (a l) ^ 2 * r l) - r i₁ * ∑ l : Fin m, (a l) ^ 2 := by
      have h1 : ∀ l : Fin m, (a l) ^ 2 * (r l - r i₁) = (a l) ^ 2 * r l - r i₁ * (a l) ^ 2 := fun l => by ring
      simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [ha_norm_sq, hsub_sum]
    by_cases hki : k = i₁ <;> simp [hki] <;> ring
  have hg'_d0 : HasDerivAt g'
      (r k * r i₁ + 2 * u1 k * u3 i₁ i₁ k +
        u 0 * (u4 i₁ i₁ k k + (if k = i₁ then 2 * r i₁ else 0) +
          4 * ∑ l : Fin m, a l * u3 i₁ l k + 2 * ∑ l : Fin m, (a l) ^ 2 * (r l - r i₁)) -
        ((m : ℝ) * α - 1) / ((m : ℝ) * α) *
          (r k ^ 2 + ∑ j : Fin m, u1 j * u3 j k k - u 0 * r k)) 0 := by
    have h1 := (hfu1_d k 0).mul (hq_d 0)
    have h2 := (hfu_d 0).mul hq'_d0
    have h3 := hB'_d0.const_mul (((m : ℝ) * α - 1) / (2 * (m : ℝ) * α))
    refine ((h1.add h2).sub h3).congr_deriv ?_
    have h2kk : f_u2 k k 0 = r k := by simpa [f_u2, γ] using hH0 k k
    have hu0 : f_u 0 = u 0 := by simp [f_u, γ]
    have hu1k : f_u1 k 0 = u1 k := by simp [f_u1, u1, γ]
    have hq0 : q 0 = r i₁ := by dsimp only [q]; rw [hnum0, hden0, div_one]
    have hq'0 : q' 0 = u3 i₁ i₁ k := by
      dsimp only [q']; rw [hnum'0, hden0, hden'0]
      simp_rw [hw₀_val]
      simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
    rw [h2kk, hu0, hu1k, hq0, hq'0]; ring
  exact (deriv1_eq_zero_and_deriv2_nonpos_of_isMax hg_d hg'_d0 hg_max).2

/-- At any global maximum of `bcdW` (for `2 ≤ m`, `1 / 2 < α`), the point is **umbilic**
(`r k = r i₁` for all `k`) and **stationary** (`u1 k = 0` for all `k`). -/
private lemma umbilic_and_grad_zero_at_isMax_bcdW {m : ℕ} (hm : 2 ≤ m) {α : ℝ} (hα : 1 / 2 < α)
    {L : ConvexBody (E (m + 1))} (hL_int : HasOriginInInterior L)
    (hL_sm : L.IsSmoothStrictlyConvex)
    (hK_eq : ∀ u : Sphere (m + 1), L.gaussCurvature u = (L.innerSupportFun u.1) ^ α⁻¹)
    {r : Fin m → ℝ} (hr : ∀ i, 0 < r i)
    (hdiag : ∀ i : Fin m,
      fderiv ℝ (∇ (gnomonicSupportFn L (LinearIsometryEquiv.refl ℝ (E (m + 1))))) 0
        (EuclideanSpace.single i 1) = r i • EuclideanSpace.single i 1)
    (hmaxW : ∀ x : Sphere (m + 1), bcdW m α L.innerSupportFun x.1 ≤ bcdW m α L.innerSupportFun (northPoleVec m)) :
    let u := gnomonicSupportFn L (LinearIsometryEquiv.refl ℝ (E (m + 1)))
    let e : Fin m → E m := fun i => EuclideanSpace.single i 1
    (∃ r₀ : ℝ, 0 < r₀ ∧ ∀ i : Fin m, r i = r₀) ∧
    (∀ i : Fin m, fderiv ℝ u 0 (e i) = 0) := by
  intro u e
  have hα_pos : 0 < α := by linarith
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hm_ge2 : (2 : ℝ) ≤ m := Nat.ofNat_le_cast.mpr hm
  have hma_gt1 : 1 < (m : ℝ) * α := by nlinarith
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨i₁, _, hi₁_max⟩ := Finset.exists_max_image Finset.univ r hne
  have hi₁ : ∀ i : Fin m, r i ≤ r i₁ := fun i => hi₁_max i (Finset.mem_univ i)
  have hu_eq : u = fun y => L.innerSupportFun (gnomonicLift y) := funext fun y => by
    dsimp only [u, gnomonicSupportFn]; exact supportFn_eq_innerSupportFun L _
  have hu_cd : ContDiff ℝ ∞ u := by
    rw [hu_eq, ← contDiffOn_univ]
    exact hL_sm.contDiffOn.comp (contDiff_gnomonicLift m).contDiffOn fun y _ => gnomonicLift_ne_zero y
  have hu_pos : ∀ y : E m, 0 < u y := fun y =>
    gnomonicSupportFn_pos_of_hasOriginInInterior hL_int _ y
  have hdet : ∀ y : E m, (fderiv ℝ (∇ u) y).det =
      (1 + ‖y‖ ^ 2) ^ (-(((m : ℝ) + 2 - α⁻¹) / 2)) * (u y) ^ (-α⁻¹) := fun y => by
    rw [(det_fderiv_grad_gnomonicSupportFn_of_isC2Plus hL_sm.isC2Plus y).2, hK_eq (gnomonicSphere y)]
    have hhs : L.innerSupportFun (gnomonicSphere y).1 = (1 + ‖y‖ ^ 2) ^ (-(1 / 2 : ℝ)) * u y := by
      rw [← supportFn_eq_innerSupportFun]
      have h1 := gnomonicSupportFn_eq_mul_supportOnSphere L (LinearIsometryEquiv.refl ℝ (E (m + 1))) y
      change u y = Real.sqrt (1 + ‖y‖ ^ 2) * supportFn L (gnomonicSphere y).1 at h1
      have hpos : 0 < 1 + ‖y‖ ^ 2 := by positivity
      rw [Real.sqrt_eq_rpow] at h1
      have hinv : (1 + ‖y‖ ^ 2) ^ (-(1 / 2 : ℝ)) * (1 + ‖y‖ ^ 2) ^ (1 / 2 : ℝ) = 1 := by
        rw [← Real.rpow_add hpos, neg_add_cancel, Real.rpow_zero]
      calc supportFn L (gnomonicSphere y).1
          = ((1 + ‖y‖ ^ 2) ^ (-(1 / 2 : ℝ)) * (1 + ‖y‖ ^ 2) ^ (1 / 2 : ℝ)) *
              supportFn L (gnomonicSphere y).1 := by rw [hinv, one_mul]
        _ = (1 + ‖y‖ ^ 2) ^ (-(1 / 2 : ℝ)) *
              ((1 + ‖y‖ ^ 2) ^ (1 / 2 : ℝ) * supportFn L (gnomonicSphere y).1) := by ring
        _ = (1 + ‖y‖ ^ 2) ^ (-(1 / 2 : ℝ)) * u y := by rw [← h1]
    have hpos : 0 < 1 + ‖y‖ ^ 2 := by positivity
    rw [hhs, Real.mul_rpow (Real.rpow_nonneg hpos.le _) (hu_pos y).le,
      ← Real.rpow_mul hpos.le, mul_inv,
      ← Real.rpow_neg hpos.le, ← Real.rpow_neg (hu_pos y).le, ← mul_assoc, ← Real.rpow_add hpos]
    congr 2; ring
  obtain ⟨hu3_symm_raw, hu4_symm_raw, hEq1_raw, hEq2_raw⟩ :=
    log_det_hessian_derivs_at_zero hα_pos hu_cd hu_pos hr hdiag hdet
  let u1 : Fin m → ℝ := fun i => fderiv ℝ u 0 (e i)
  let u3 : Fin m → Fin m → Fin m → ℝ := fun i j k =>
    fderiv ℝ (fun y => fderiv ℝ (fderiv ℝ u) y (e i) (e j)) 0 (e k)
  let u4 : Fin m → Fin m → Fin m → Fin m → ℝ := fun i j k l =>
    fderiv ℝ (fun y => fderiv ℝ (fun z => fderiv ℝ (fderiv ℝ u) z (e i) (e j)) y (e k)) 0 (e l)
  have hu3_symm : ∀ i j k, u3 i j k = u3 j i k ∧ u3 i j k = u3 i k j := hu3_symm_raw
  have hu4_symm : ∀ i j k l, u4 i j k l = u4 k l i j ∧ u4 i j k l = u4 i j l k := hu4_symm_raw
  have hEq1 : ∀ k, ∑ i : Fin m, (r i)⁻¹ * u3 i i k = -α⁻¹ * (u1 k / u 0) := hEq1_raw
  have hEq2 : ∀ k l, ∑ i : Fin m, (r i)⁻¹ * u4 i i k l =
      (∑ i : Fin m, ∑ j : Fin m, (r i)⁻¹ * (r j)⁻¹ * u3 i j k * u3 i j l -
        if k = l then (m : ℝ) + 2 - α⁻¹ + α⁻¹ * (r k / u 0) else 0) +
      α⁻¹ * (u1 k * u1 l / (u 0) ^ 2) := hEq2_raw
  -- Step A: 1st-derivative consequences!
  have h1_i₁ : ∀ k : Fin m,
      u 0 * u3 i₁ i₁ k = (((m : ℝ) * α - 1) / ((m : ℝ) * α) * r k - r i₁) * u1 k := fun k => by
    have h := (psi_line_derivs_at_zero hL_int hL_sm α hr hdiag hi₁ hmaxW k (e i₁) 0
      (by simp [e]) (fun i hi => by
        have : i = i₁ := by
          by_contra hne; exact hi (by simp [e, hne])
        subst this; rfl) (fun _ _ => rfl)).1
    have hs : ∑ i : Fin m, ∑ j : Fin m, (e i₁) i * (e i₁) j * u3 i j k = u3 i₁ i₁ k := by
      simp [e]
    change u1 k * r i₁ + u 0 * ∑ i : Fin m, ∑ j : Fin m, (e i₁) i * (e i₁) j * u3 i j k -
      ((m : ℝ) * α - 1) / ((m : ℝ) * α) * (r k * u1 k) = 0 at h
    rw [hs] at h; linarith
  have hu1_max_zero : ∀ l : Fin m, r l = r i₁ → l ≠ i₁ → u1 l = 0 := fun l hrl hne_l => by
    have h1_l : ∀ k : Fin m,
        u 0 * u3 l l k = (((m : ℝ) * α - 1) / ((m : ℝ) * α) * r k - r i₁) * u1 k := fun k => by
      have h := (psi_line_derivs_at_zero hL_int hL_sm α hr hdiag hi₁ hmaxW k (e l) 0
        (by simp [e]) (fun i hi => by
          have : i = l := by
            by_contra hne; exact hi (by simp [e, hne])
          subst this; exact hrl) (fun _ _ => rfl)).1
      have hs : ∑ i : Fin m, ∑ j : Fin m, (e l) i * (e l) j * u3 i j k = u3 l l k := by
        simp [e]
      change u1 k * r i₁ + u 0 * ∑ i : Fin m, ∑ j : Fin m, (e l) i * (e l) j * u3 i j k -
        ((m : ℝ) * α - 1) / ((m : ℝ) * α) * (r k * u1 k) = 0 at h
      rw [hs] at h; linarith
    let w_mix : E m := (Real.sqrt 2)⁻¹ • (e i₁ + e l)
    have hw_norm : ‖w_mix‖ = 1 := by
      have hsq : ‖w_mix‖ ^ 2 = 1 := by
        dsimp only [w_mix]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)), mul_pow, inv_pow,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), norm_add_sq_real]
        have horth : ⟪e i₁, e l⟫ = 0 := by simp [e, hne_l.symm]
        simp [e, horth]; norm_num
      nlinarith [norm_nonneg w_mix]
    have h_mix := (psi_line_derivs_at_zero hL_int hL_sm α hr hdiag hi₁ hmaxW i₁ w_mix 0 hw_norm
      (fun i hi => by
        by_cases h1 : i = i₁
        · subst h1; rfl
        · by_cases h2 : i = l
          · subst h2; exact hrl
          · exfalso; exact hi (by simp [w_mix, e, h1, h2]))
      (fun _ _ => rfl)).1
    change u1 i₁ * r i₁ + u 0 * ∑ i : Fin m, ∑ j : Fin m, w_mix i * w_mix j * u3 i j i₁ -
      ((m : ℝ) * α - 1) / ((m : ℝ) * α) * (r i₁ * u1 i₁) = 0 at h_mix
    have hsum_mix : ∑ i : Fin m, ∑ j : Fin m, w_mix i * w_mix j * u3 i j i₁ =
        (u3 i₁ i₁ i₁ + 2 * u3 i₁ l i₁ + u3 l l i₁) / 2 := by
      have hc : ∀ i : Fin m, w_mix i = (Real.sqrt 2)⁻¹ * ((if i = i₁ then 1 else 0) + (if i = l then 1 else 0)) := fun i => by
        by_cases h1 : i = i₁ <;> by_cases h2 : i = l <;> simp [w_mix, e, h1, h2, hne_l, hne_l.symm]
      simp_rw [hc]
      have hterm : ∀ i j : Fin m,
          (Real.sqrt 2)⁻¹ * ((if i = i₁ then (1 : ℝ) else 0) + (if i = l then 1 else 0)) *
          ((Real.sqrt 2)⁻¹ * ((if j = i₁ then 1 else 0) + (if j = l then 1 else 0))) * u3 i j i₁ =
          ((if i = i₁ then (1 : ℝ) else 0) * (if j = i₁ then 1 else 0) * u3 i j i₁ +
           (if i = i₁ then 1 else 0) * (if j = l then 1 else 0) * u3 i j i₁ +
           (if i = l then 1 else 0) * (if j = i₁ then 1 else 0) * u3 i j i₁ +
           (if i = l then 1 else 0) * (if j = l then 1 else 0) * u3 i j i₁) / 2 := fun i j => by
        have hsq2 : ((Real.sqrt 2)⁻¹) ^ 2 = 1 / 2 := by rw [inv_pow, Real.sq_sqrt (by norm_num)]; ring
        calc _ = ((Real.sqrt 2)⁻¹) ^ 2 *
              (((if i = i₁ then (1 : ℝ) else 0) + (if i = l then 1 else 0)) *
               ((if j = i₁ then 1 else 0) + (if j = l then 1 else 0)) * u3 i j i₁) := by ring
          _ = _ := by rw [hsq2]; ring
      simp_rw [hterm, ← Finset.sum_div, Finset.sum_add_distrib]
      have h1 : ∑ i : Fin m, ∑ j : Fin m, (if i = i₁ then (1 : ℝ) else 0) * (if j = i₁ then 1 else 0) * u3 i j i₁ = u3 i₁ i₁ i₁ := by
        simp [ite_mul, mul_ite]
      have h2 : ∑ i : Fin m, ∑ j : Fin m, (if i = i₁ then (1 : ℝ) else 0) * (if j = l then 1 else 0) * u3 i j i₁ = u3 i₁ l i₁ := by
        simp [ite_mul, mul_ite]
      have h3 : ∑ i : Fin m, ∑ j : Fin m, (if i = l then (1 : ℝ) else 0) * (if j = i₁ then 1 else 0) * u3 i j i₁ = u3 l i₁ i₁ := by
        simp [ite_mul, mul_ite]
      have h4 : ∑ i : Fin m, ∑ j : Fin m, (if i = l then (1 : ℝ) else 0) * (if j = l then 1 else 0) * u3 i j i₁ = u3 l l i₁ := by
        simp [ite_mul, mul_ite]
      rw [h1, h2, h3, h4, (hu3_symm l i₁ i₁).1]; ring
    rw [hsum_mix] at h_mix
    have hu3_0 : u3 i₁ l i₁ = 0 := by
      have ha := h1_i₁ i₁; have hb := h1_l i₁
      have hprod : u 0 * u3 i₁ l i₁ = 0 := by linarith
      exact (mul_eq_zero.mp hprod).resolve_left (hu_pos 0).ne'
    have hu3_i₁i₁l : u3 i₁ i₁ l = 0 := by rw [(hu3_symm i₁ i₁ l).2, hu3_0]
    have h1l := h1_i₁ l
    rw [hu3_i₁i₁l, mul_zero, hrl] at h1l
    have hcoef : ((m : ℝ) * α - 1) / ((m : ℝ) * α) * r i₁ - r i₁ = -(r i₁ / ((m : ℝ) * α)) := by
      field_simp [hm_pos.ne', hα_pos.ne']; ring
    rw [hcoef] at h1l
    have hne_c : -(r i₁ / ((m : ℝ) * α)) ≠ 0 := neg_ne_zero.mpr (div_ne_zero (hr i₁).ne' (mul_pos hm_pos hα_pos).ne')
    exact (mul_eq_zero.mp h1l.symm).resolve_left hne_c
  -- Step B: 2nd-derivative inequality with optimal `a_k` for each `k : Fin m`!
  let Irest : Finset (Fin m) := Finset.univ.filter fun l => r l < r i₁
  have h2_each : ∀ k : Fin m,
      r k * r i₁ + 2 * u1 k * u3 i₁ i₁ k +
      u 0 * (u4 i₁ i₁ k k + (if k = i₁ then 2 * r i₁ else 0) +
        2 * ∑ l ∈ Irest, (r i₁ - r l)⁻¹ * (u3 i₁ l k) ^ 2) -
      ((m : ℝ) * α - 1) / ((m : ℝ) * α) *
        (r k ^ 2 + ∑ j : Fin m, u1 j * u3 j k k - u 0 * r k) ≤ 0 := fun k => by
    let ak : E m := WithLp.toLp 2 fun l : Fin m => if r l < r i₁ then u3 i₁ l k / (r i₁ - r l) else 0
    have hak_orth : ∀ l : Fin m, r l = r i₁ → ak l = 0 := fun l hrl => by
      change (if r l < r i₁ then _ else 0) = 0; simp [hrl]
    have h2 := (psi_line_derivs_at_zero hL_int hL_sm α hr hdiag hi₁ hmaxW k (e i₁) ak
      (by simp [e]) (fun i hi => by
        have : i = i₁ := by
          by_contra hne; exact hi (by simp [e, hne])
        subst this; rfl) hak_orth).2 rfl
    change r k * r i₁ + 2 * u1 k * u3 i₁ i₁ k +
      u 0 * (u4 i₁ i₁ k k + (if k = i₁ then 2 * r i₁ else 0) +
        4 * ∑ l : Fin m, ak l * u3 i₁ l k + 2 * ∑ l : Fin m, (ak l) ^ 2 * (r l - r i₁)) -
      ((m : ℝ) * α - 1) / ((m : ℝ) * α) *
        (r k ^ 2 + ∑ j : Fin m, u1 j * u3 j k k - u 0 * r k) ≤ 0 at h2
    have hopt : 4 * ∑ l : Fin m, ak l * u3 i₁ l k + 2 * ∑ l : Fin m, (ak l) ^ 2 * (r l - r i₁) =
        2 * ∑ l ∈ Irest, (r i₁ - r l)⁻¹ * (u3 i₁ l k) ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum,
        ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l : Fin m => r l < r i₁)]
      have hzero : ∑ l ∈ Finset.univ.filter (fun l : Fin m => ¬ r l < r i₁),
          (4 * (ak l * u3 i₁ l k) + 2 * ((ak l) ^ 2 * (r l - r i₁))) = 0 := by
        refine Finset.sum_eq_zero fun l hl => ?_
        have hnl : ¬ r l < r i₁ := (Finset.mem_filter.mp hl).2
        have hak0 : ak l = 0 := by change (if r l < r i₁ then _ else 0) = 0; simp [hnl]
        rw [hak0]; ring
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun l hl => ?_
      have hlt : r l < r i₁ := (Finset.mem_filter.mp hl).2
      have hsub_ne : r i₁ - r l ≠ 0 := (sub_pos.mpr hlt).ne'
      have hakl : ak l = u3 i₁ l k / (r i₁ - r l) := by
        change (if r l < r i₁ then _ else 0) = _; simp [hlt]
      rw [hakl]; field_simp [hsub_ne]; ring
    rw [add_assoc (u4 i₁ i₁ k k + if k = i₁ then 2 * r i₁ else 0), hopt] at h2
    exact h2
  -- Step C: Multiply by `α * u 0 * (r k)⁻¹ > 0`, sum over `k`, substitute Eq (I) & (II),
  -- and derive BCD lines 446–447!
  have hsum_le0 : ∑ k : Fin m, α * u 0 * (r k)⁻¹ *
      (r k * r i₁ + 2 * u1 k * u3 i₁ i₁ k +
      u 0 * (u4 i₁ i₁ k k + (if k = i₁ then 2 * r i₁ else 0) +
        2 * ∑ l ∈ Irest, (r i₁ - r l)⁻¹ * (u3 i₁ l k) ^ 2) -
      ((m : ℝ) * α - 1) / ((m : ℝ) * α) *
        (r k ^ 2 + ∑ j : Fin m, u1 j * u3 j k k - u 0 * r k)) ≤ 0 :=
    Finset.sum_nonpos fun k _ => mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (mul_nonneg hα_pos.le (hu_pos 0).le) (inv_nonneg.mpr (hr k).le)) (h2_each k)
  let T : ℝ := ∑ k : Fin m, r k
  -- Evaluate the LHS of `hsum_le0` by substituting Eq (I) and Eq (II) (at `k = l = i₁`)!
  have hsum_ge :
      (∑ k ∈ Irest, (((m : ℝ) * α - 1) / ((m : ℝ) * α) + 2 / (m : ℝ) +
          2 / ((m : ℝ) ^ 2 * α) * (r k / (r i₁ - r k))) * (u1 k) ^ 2) +
      ((m : ℝ) - 1) / ((m : ℝ) ^ 2 * α) * (2 * (m : ℝ) * α - 1) * (u1 i₁) ^ 2 +
      ((m : ℝ) * α - 1) * u 0 * (r i₁ - T / (m : ℝ)) ≤ 0 := by
    -- Lower bound the nonnegative `u3` quadratic part: keep only `(i₁, i₁, i₁)` and `(i₁, k, i₁), (k, i₁, i₁)` + `(k=i₁, l=k)` for `k ∈ Irest`!
    have hu3_quad_ge :
        (r i₁)⁻¹ ^ 2 * (u3 i₁ i₁ i₁) ^ 2 +
        ∑ k ∈ Irest, (2 * (r k)⁻¹ * (r i₁ - r k)⁻¹) * (u3 i₁ i₁ k) ^ 2 ≤
        (∑ i : Fin m, ∑ j : Fin m, (r i)⁻¹ * (r j)⁻¹ * (u3 i j i₁) ^ 2) +
        2 * ∑ k : Fin m, (r k)⁻¹ * ∑ l ∈ Irest, (r i₁ - r l)⁻¹ * (u3 i₁ l k) ^ 2 := by
      -- Part 1: keep `(i, j) = (i₁, i₁)` and `(i, j) = (i₁, k), (k, i₁)` for `k ∈ Irest` in the double sum!
      have hpart1 : (r i₁)⁻¹ ^ 2 * (u3 i₁ i₁ i₁) ^ 2 +
          ∑ k ∈ Irest, 2 * (r i₁)⁻¹ * (r k)⁻¹ * (u3 i₁ i₁ k) ^ 2 ≤
          ∑ i : Fin m, ∑ j : Fin m, (r i)⁻¹ * (r j)⁻¹ * (u3 i j i₁) ^ 2 := by
        let G : Fin m → Fin m → ℝ := fun i j => (r i)⁻¹ * (r j)⁻¹ * (u3 i j i₁) ^ 2
        have hG_nn : ∀ i j, 0 ≤ G i j := fun i j =>
          mul_nonneg (mul_nonneg (inv_nonneg.mpr (hr i).le) (inv_nonneg.mpr (hr j).le)) (sq_nonneg _)
        have hpt : ∀ i j : Fin m,
            (if i = i₁ ∧ j = i₁ then G i j else 0) +
            (if i = i₁ ∧ j ∈ Irest then G i j else 0) +
            (if i ∈ Irest ∧ j = i₁ then G i j else 0) ≤ G i j := fun i j => by
          have hi₁_not : i₁ ∉ Irest := by simp [Irest]
          by_cases h1 : i = i₁ ∧ j = i₁
          · rcases h1 with ⟨hi_eq, hj_eq⟩; rw [hi_eq, hj_eq]; simp [hi₁_not]
          · by_cases h2 : i = i₁ ∧ j ∈ Irest
            · rcases h2 with ⟨hi_eq, hj⟩
              have hne : j ≠ i₁ := fun h => hi₁_not (h ▸ hj)
              rw [hi_eq]; simp [hi₁_not, hj, hne]
            · by_cases h3 : i ∈ Irest ∧ j = i₁
              · rcases h3 with ⟨hi, hj_eq⟩
                have hne : i ≠ i₁ := fun h => hi₁_not (h ▸ hi)
                rw [hj_eq]; simp [hi₁_not, hi, hne]
              · simp [h1, h2, h3, hG_nn i j]
        have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
          Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hpt i j
        simp_rw [Finset.sum_add_distrib] at hs
        have ha : ∑ i : Fin m, ∑ j : Fin m, (if i = i₁ ∧ j = i₁ then G i j else 0) =
            (r i₁)⁻¹ ^ 2 * (u3 i₁ i₁ i₁) ^ 2 := by
          have h1 : ∀ i : Fin m, ∑ j : Fin m, (if i = i₁ ∧ j = i₁ then G i j else 0) =
              if i = i₁ then G i₁ i₁ else 0 := fun i => by
            by_cases hi : i = i₁ <;> simp [hi]
          simp_rw [h1]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          dsimp only [G]; ring
        have hb : ∑ i : Fin m, ∑ j : Fin m, (if i = i₁ ∧ j ∈ Irest then G i j else 0) =
            ∑ k ∈ Irest, (r i₁)⁻¹ * (r k)⁻¹ * (u3 i₁ i₁ k) ^ 2 := by
          have h1 : ∀ i : Fin m, ∑ j : Fin m, (if i = i₁ ∧ j ∈ Irest then G i j else 0) =
              if i = i₁ then ∑ k ∈ Irest, G i₁ k else 0 := fun i => by
            by_cases hi : i = i₁
            · subst hi; simp
            · simp [hi]
          simp_rw [h1]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          refine Finset.sum_congr rfl fun k _ => by dsimp only [G]; rw [(hu3_symm i₁ k i₁).2]
        have hc : ∑ i : Fin m, ∑ j : Fin m, (if i ∈ Irest ∧ j = i₁ then G i j else 0) =
            ∑ k ∈ Irest, (r i₁)⁻¹ * (r k)⁻¹ * (u3 i₁ i₁ k) ^ 2 := by
          rw [Finset.sum_comm]
          have h1 : ∀ j : Fin m, ∑ i : Fin m, (if i ∈ Irest ∧ j = i₁ then G i j else 0) =
              if j = i₁ then ∑ k ∈ Irest, G k i₁ else 0 := fun j => by
            by_cases hj : j = i₁
            · subst hj; simp
            · simp [hj]
          simp_rw [h1]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          refine Finset.sum_congr rfl fun k _ => by
            dsimp only [G]; rw [(hu3_symm k i₁ i₁).1, (hu3_symm i₁ k i₁).2]; ring
        rw [ha, hb, hc] at hs
        have hcomb : ∑ k ∈ Irest, (r i₁)⁻¹ * (r k)⁻¹ * (u3 i₁ i₁ k) ^ 2 +
            ∑ k ∈ Irest, (r i₁)⁻¹ * (r k)⁻¹ * (u3 i₁ i₁ k) ^ 2 =
            ∑ k ∈ Irest, 2 * (r i₁)⁻¹ * (r k)⁻¹ * (u3 i₁ i₁ k) ^ 2 := by
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ => by ring
        linarith
      -- Part 2: keep only `k = i₁` in `2 * ∑ k, (r k)⁻¹ * ∑ l ∈ Irest, (r i₁ - r l)⁻¹ * (u3 i₁ l k)²`!
      have hpart2 : 2 * (r i₁)⁻¹ * ∑ l ∈ Irest, (r i₁ - r l)⁻¹ * (u3 i₁ i₁ l) ^ 2 ≤
          2 * ∑ k : Fin m, (r k)⁻¹ * ∑ l ∈ Irest, (r i₁ - r l)⁻¹ * (u3 i₁ l k) ^ 2 := by
        have hterm_ge := Finset.single_le_sum
          (f := fun k : Fin m => (r k)⁻¹ * ∑ l ∈ Irest, (r i₁ - r l)⁻¹ * (u3 i₁ l k) ^ 2)
          (fun k _ => mul_nonneg (inv_nonneg.mpr (hr k).le)
            (Finset.sum_nonneg fun l hl => mul_nonneg (inv_nonneg.mpr (sub_pos.mpr (Finset.mem_filter.mp hl).2).le)
              (sq_nonneg _))) (Finset.mem_univ i₁)
        have hsym : ∑ l ∈ Irest, (r i₁ - r l)⁻¹ * (u3 i₁ l i₁) ^ 2 =
            ∑ l ∈ Irest, (r i₁ - r l)⁻¹ * (u3 i₁ i₁ l) ^ 2 :=
          Finset.sum_congr rfl fun l _ => by rw [(hu3_symm i₁ l i₁).2]
        rw [hsym] at hterm_ge; linarith
      have hcombine : ∑ k ∈ Irest, 2 * (r i₁)⁻¹ * (r k)⁻¹ * (u3 i₁ i₁ k) ^ 2 +
          2 * (r i₁)⁻¹ * ∑ k ∈ Irest, (r i₁ - r k)⁻¹ * (u3 i₁ i₁ k) ^ 2 =
          ∑ k ∈ Irest, (2 * (r k)⁻¹ * (r i₁ - r k)⁻¹) * (u3 i₁ i₁ k) ^ 2 := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hlt : r k < r i₁ := (Finset.mem_filter.mp hk).2
        field_simp [(hr i₁).ne', (hr k).ne', (sub_pos.mpr hlt).ne']; ring
      linarith
    -- Now expand `hsum_le0` cleanly using Eq (I) and Eq (II) at `i₁`!
    have hexpand : ∑ k : Fin m, α * u 0 * (r k)⁻¹ *
        (r k * r i₁ + 2 * u1 k * u3 i₁ i₁ k +
        u 0 * (u4 i₁ i₁ k k + (if k = i₁ then 2 * r i₁ else 0) +
          2 * ∑ l ∈ Irest, (r i₁ - r l)⁻¹ * (u3 i₁ l k) ^ 2) -
        ((m : ℝ) * α - 1) / ((m : ℝ) * α) *
          (r k ^ 2 + ∑ j : Fin m, u1 j * u3 j k k - u 0 * r k)) =
      ((m : ℝ) * α - 1) * u 0 * (r i₁ - T / (m : ℝ)) +
      α * (u 0) ^ 2 * ((∑ i : Fin m, ∑ j : Fin m, (r i)⁻¹ * (r j)⁻¹ * (u3 i j i₁) ^ 2) +
        2 * ∑ k : Fin m, (r k)⁻¹ * ∑ l ∈ Irest, (r i₁ - r l)⁻¹ * (u3 i₁ l k) ^ 2) +
      (u1 i₁) ^ 2 +
      2 * α * u 0 * ∑ k : Fin m, (r k)⁻¹ * u1 k * u3 i₁ i₁ k +
      ((m : ℝ) * α - 1) / ((m : ℝ) * α) * ∑ j : Fin m, (u1 j) ^ 2 := by
      have hterm : ∀ k : Fin m, α * u 0 * (r k)⁻¹ *
          (r k * r i₁ + 2 * u1 k * u3 i₁ i₁ k +
          u 0 * (u4 i₁ i₁ k k + (if k = i₁ then 2 * r i₁ else 0) +
            2 * ∑ l ∈ Irest, (r i₁ - r l)⁻¹ * (u3 i₁ l k) ^ 2) -
          ((m : ℝ) * α - 1) / ((m : ℝ) * α) *
            (r k ^ 2 + ∑ j : Fin m, u1 j * u3 j k k - u 0 * r k)) =
          (α * u 0 * r i₁ - ((m : ℝ) * α - 1) / (m : ℝ) * u 0 * r k + ((m : ℝ) * α - 1) / (m : ℝ) * (u 0) ^ 2) +
          2 * α * u 0 * ((r k)⁻¹ * u1 k * u3 i₁ i₁ k) +
          α * (u 0) ^ 2 * ((r k)⁻¹ * u4 k k i₁ i₁) +
          α * (u 0) ^ 2 * (if k = i₁ then 2 else 0) +
          2 * α * (u 0) ^ 2 * ((r k)⁻¹ * ∑ l ∈ Irest, (r i₁ - r l)⁻¹ * (u3 i₁ l k) ^ 2) -
          ((m : ℝ) * α - 1) / (m : ℝ) * u 0 * ∑ j : Fin m, u1 j * ((r k)⁻¹ * u3 k k j) := fun k => by
        have h4 : u4 i₁ i₁ k k = u4 k k i₁ i₁ := (hu4_symm i₁ i₁ k k).1
        have h3 : α * u 0 * (r k)⁻¹ * (((m : ℝ) * α - 1) / ((m : ℝ) * α) * ∑ j : Fin m, u1 j * u3 j k k) =
            ((m : ℝ) * α - 1) / (m : ℝ) * u 0 * ∑ j : Fin m, u1 j * ((r k)⁻¹ * u3 k k j) := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hs : u3 j k k = u3 k k j := ((hu3_symm j k k).1).trans (hu3_symm k j k).2
          rw [hs]; field_simp [(hr k).ne', hm_pos.ne', hα_pos.ne']
        have hexp : α * u 0 * (r k)⁻¹ *
            (r k * r i₁ + 2 * u1 k * u3 i₁ i₁ k +
            u 0 * (u4 i₁ i₁ k k + (if k = i₁ then 2 * r i₁ else 0) +
              2 * ∑ l ∈ Irest, (r i₁ - r l)⁻¹ * (u3 i₁ l k) ^ 2) -
            ((m : ℝ) * α - 1) / ((m : ℝ) * α) *
              (r k ^ 2 + ∑ j : Fin m, u1 j * u3 j k k - u 0 * r k)) =
            (α * u 0 * r i₁ - ((m : ℝ) * α - 1) / (m : ℝ) * u 0 * r k + ((m : ℝ) * α - 1) / (m : ℝ) * (u 0) ^ 2) +
            2 * α * u 0 * ((r k)⁻¹ * u1 k * u3 i₁ i₁ k) +
            α * (u 0) ^ 2 * ((r k)⁻¹ * u4 k k i₁ i₁) +
            α * (u 0) ^ 2 * (if k = i₁ then 2 else 0) +
            2 * α * (u 0) ^ 2 * ((r k)⁻¹ * ∑ l ∈ Irest, (r i₁ - r l)⁻¹ * (u3 i₁ l k) ^ 2) -
            α * u 0 * (r k)⁻¹ * (((m : ℝ) * α - 1) / ((m : ℝ) * α) * ∑ j : Fin m, u1 j * u3 j k k) := by
          rw [h4]
          by_cases hki : k = i₁
          · subst hki; simp only [↓reduceIte]; field_simp [(hr k).ne', hm_pos.ne', hα_pos.ne']; ring
          · simp only [hki, ↓reduceIte]; field_simp [(hr k).ne', hm_pos.ne', hα_pos.ne']; ring
        rw [hexp, h3]
      simp_rw [hterm]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_add_distrib, Finset.sum_add_distrib]
      have hs1 : ∑ k : Fin m, (α * u 0 * r i₁ - ((m : ℝ) * α - 1) / (m : ℝ) * u 0 * r k +
            ((m : ℝ) * α - 1) / (m : ℝ) * (u 0) ^ 2) =
          (m : ℝ) * α * u 0 * r i₁ - ((m : ℝ) * α - 1) / (m : ℝ) * u 0 * T + ((m : ℝ) * α - 1) * (u 0) ^ 2 := by
        have hmid : ∑ k : Fin m, ((m : ℝ) * α - 1) / (m : ℝ) * u 0 * r k =
            ((m : ℝ) * α - 1) / (m : ℝ) * u 0 * T :=
          (Finset.mul_sum Finset.univ r (((m : ℝ) * α - 1) / (m : ℝ) * u 0)).symm
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hmid, Finset.sum_const, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
        field_simp [hm_pos.ne']
      have hs2 : ∑ k : Fin m, 2 * α * u 0 * ((r k)⁻¹ * u1 k * u3 i₁ i₁ k) =
          2 * α * u 0 * ∑ k : Fin m, (r k)⁻¹ * u1 k * u3 i₁ i₁ k := by rw [← Finset.mul_sum]
      have hs3 : ∑ k : Fin m, α * (u 0) ^ 2 * ((r k)⁻¹ * u4 k k i₁ i₁) =
          α * (u 0) ^ 2 * (∑ i : Fin m, ∑ j : Fin m, (r i)⁻¹ * (r j)⁻¹ * (u3 i j i₁) ^ 2 -
            ((m : ℝ) + 2 - α⁻¹ + α⁻¹ * (r i₁ / u 0)) + α⁻¹ * ((u1 i₁) ^ 2 / (u 0) ^ 2)) := by
        rw [← Finset.mul_sum]
        have h2 := hEq2 i₁ i₁; simp only [↓reduceIte] at h2
        congr 1; rw [h2]; congr 1; congr 1
        · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        · ring
      have hs4 : ∑ k : Fin m, α * (u 0) ^ 2 * (if k = i₁ then (2 : ℝ) else 0) = 2 * α * (u 0) ^ 2 := by
        rw [← Finset.mul_sum]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
      have hs5 : ∑ k : Fin m, 2 * α * (u 0) ^ 2 * ((r k)⁻¹ * ∑ l ∈ Irest, (r i₁ - r l)⁻¹ * (u3 i₁ l k) ^ 2) =
          2 * α * (u 0) ^ 2 * ∑ k : Fin m, (r k)⁻¹ * ∑ l ∈ Irest, (r i₁ - r l)⁻¹ * (u3 i₁ l k) ^ 2 := by
        rw [← Finset.mul_sum]
      have hs6 : ∑ k : Fin m, ((m : ℝ) * α - 1) / (m : ℝ) * u 0 * ∑ j : Fin m, u1 j * ((r k)⁻¹ * u3 k k j) =
          -(((m : ℝ) * α - 1) / ((m : ℝ) * α)) * ∑ j : Fin m, (u1 j) ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        have hi : ∀ j : Fin m, ∑ k : Fin m, u1 j * ((r k)⁻¹ * u3 k k j) = -α⁻¹ * ((u1 j) ^ 2 / u 0) := fun j => by
          rw [← Finset.mul_sum, hEq1 j]; ring
        simp_rw [hi, ← Finset.mul_sum, ← Finset.sum_div]
        field_simp [hm_pos.ne', hα_pos.ne', (hu_pos 0).ne']
      rw [hs1, hs2, hs3, hs4, hs5, hs6]
      field_simp [hm_pos.ne', hα_pos.ne', (hu_pos 0).ne']; ring
    rw [hexpand] at hsum_le0
    -- Apply `hu3_quad_ge` and split the `u1` sums into `k = i₁`, `k ∈ Irest`, and `r k = r i₁, k ≠ i₁` (where `u1 k = 0`)!
    have hlow := mul_le_mul_of_nonneg_left hu3_quad_ge (mul_nonneg hα_pos.le (sq_nonneg (u 0)))
    have hsplit_u1 : ∀ f : Fin m → ℝ, (∀ k : Fin m, r k = r i₁ → k ≠ i₁ → f k = 0) →
        ∑ k : Fin m, f k = f i₁ + ∑ k ∈ Irest, f k := fun f hf0 => by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin m => r k < r i₁)]
      rw [add_comm]
      congr 1
      have hsub : Finset.univ.filter (fun k : Fin m => ¬ r k < r i₁) =
          insert i₁ ((Finset.univ.filter (fun k : Fin m => ¬ r k < r i₁)).erase i₁) :=
        (Finset.insert_erase (by simp)).symm
      rw [hsub, Finset.sum_insert (Finset.notMem_erase _ _)]
      have hz : ∑ k ∈ (Finset.univ.filter (fun k : Fin m => ¬ r k < r i₁)).erase i₁, f k = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hne_k : k ≠ i₁ := Finset.ne_of_mem_erase hk
        have hge : ¬ r k < r i₁ := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hk)).2
        exact hf0 k (le_antisymm (hi₁ k) (not_lt.mp hge)) hne_k
      rw [hz, add_zero]
    have hs_u1sq : ∑ j : Fin m, (u1 j) ^ 2 = (u1 i₁) ^ 2 + ∑ k ∈ Irest, (u1 k) ^ 2 :=
      hsplit_u1 (fun j => (u1 j) ^ 2) fun k hrk hne_k => by rw [hu1_max_zero k hrk hne_k, zero_pow two_ne_zero]
    have hs_u1u3 : ∑ k : Fin m, (r k)⁻¹ * u1 k * u3 i₁ i₁ k =
        (r i₁)⁻¹ * u1 i₁ * u3 i₁ i₁ i₁ + ∑ k ∈ Irest, (r k)⁻¹ * u1 k * u3 i₁ i₁ k :=
      hsplit_u1 (fun k => (r k)⁻¹ * u1 k * u3 i₁ i₁ k) fun k hrk hne_k => by
        rw [hu1_max_zero k hrk hne_k, mul_zero, zero_mul]
    have hred_eq :
        ((m : ℝ) * α - 1) * u 0 * (r i₁ - T / (m : ℝ)) +
        α * (u 0) ^ 2 * ((r i₁)⁻¹ ^ 2 * (u3 i₁ i₁ i₁) ^ 2 +
          ∑ k ∈ Irest, (2 * (r k)⁻¹ * (r i₁ - r k)⁻¹) * (u3 i₁ i₁ k) ^ 2) +
        (u1 i₁) ^ 2 +
        2 * α * u 0 * ∑ k : Fin m, (r k)⁻¹ * u1 k * u3 i₁ i₁ k +
        ((m : ℝ) * α - 1) / ((m : ℝ) * α) * ∑ j : Fin m, (u1 j) ^ 2 =
        (∑ k ∈ Irest, (((m : ℝ) * α - 1) / ((m : ℝ) * α) + 2 / (m : ℝ) +
            2 / ((m : ℝ) ^ 2 * α) * (r k / (r i₁ - r k))) * (u1 k) ^ 2) +
        ((m : ℝ) - 1) / ((m : ℝ) ^ 2 * α) * (2 * (m : ℝ) * α - 1) * (u1 i₁) ^ 2 +
        ((m : ℝ) * α - 1) * u 0 * (r i₁ - T / (m : ℝ)) := by
      rw [hs_u1sq, hs_u1u3]
      have hu3_sub : ∀ k : Fin m, u3 i₁ i₁ k = (((m : ℝ) * α - 1) / ((m : ℝ) * α) * r k - r i₁) * u1 k / u 0 := fun k => by
        rw [← h1_i₁ k, mul_div_cancel_left₀ _ (hu_pos 0).ne']
      -- Match the `i₁` term and the `Irest` sum term-by-term!
      have hi1_eq : α * (u 0) ^ 2 * ((r i₁)⁻¹ ^ 2 * (u3 i₁ i₁ i₁) ^ 2) + (u1 i₁) ^ 2 +
          2 * α * u 0 * ((r i₁)⁻¹ * u1 i₁ * u3 i₁ i₁ i₁) + ((m : ℝ) * α - 1) / ((m : ℝ) * α) * (u1 i₁) ^ 2 =
          ((m : ℝ) - 1) / ((m : ℝ) ^ 2 * α) * (2 * (m : ℝ) * α - 1) * (u1 i₁) ^ 2 := by
        rw [hu3_sub i₁]; field_simp [(hu_pos 0).ne', (hr i₁).ne', hm_pos.ne', hα_pos.ne']; ring
      have hrest_eq : α * (u 0) ^ 2 * ∑ k ∈ Irest, (2 * (r k)⁻¹ * (r i₁ - r k)⁻¹) * (u3 i₁ i₁ k) ^ 2 +
          2 * α * u 0 * ∑ k ∈ Irest, (r k)⁻¹ * u1 k * u3 i₁ i₁ k +
          ((m : ℝ) * α - 1) / ((m : ℝ) * α) * ∑ k ∈ Irest, (u1 k) ^ 2 =
          ∑ k ∈ Irest, (((m : ℝ) * α - 1) / ((m : ℝ) * α) + 2 / (m : ℝ) +
            2 / ((m : ℝ) ^ 2 * α) * (r k / (r i₁ - r k))) * (u1 k) ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hlt : r k < r i₁ := (Finset.mem_filter.mp hk).2
        rw [hu3_sub k]
        field_simp [(hu_pos 0).ne', (hr k).ne', (sub_pos.mpr hlt).ne', hm_pos.ne', hα_pos.ne']; ring
      linarith
    linarith
  -- Step D: Every summand in `hsum_ge` is nonnegative, forcing umbilicity AND `u1 = 0`!
  have hterm1_nn : 0 ≤ ∑ k ∈ Irest, (((m : ℝ) * α - 1) / ((m : ℝ) * α) + 2 / (m : ℝ) +
      2 / ((m : ℝ) ^ 2 * α) * (r k / (r i₁ - r k))) * (u1 k) ^ 2 := by
    refine Finset.sum_nonneg fun k hk => ?_
    have hlt : r k < r i₁ := (Finset.mem_filter.mp hk).2
    have h1 : 0 < ((m : ℝ) * α - 1) / ((m : ℝ) * α) := div_pos (by linarith) (mul_pos hm_pos hα_pos)
    have h2 : 0 < 2 / (m : ℝ) := by positivity
    have h3 : 0 < 2 / ((m : ℝ) ^ 2 * α) * (r k / (r i₁ - r k)) :=
      mul_pos (by positivity) (div_pos (hr k) (sub_pos.mpr hlt))
    exact mul_nonneg (by linarith) (sq_nonneg _)
  have hterm2_coef : 0 < ((m : ℝ) - 1) / ((m : ℝ) ^ 2 * α) * (2 * (m : ℝ) * α - 1) :=
    mul_pos (div_pos (by linarith) (by positivity)) (by linarith)
  have hterm2_nn : 0 ≤ ((m : ℝ) - 1) / ((m : ℝ) ^ 2 * α) * (2 * (m : ℝ) * α - 1) * (u1 i₁) ^ 2 :=
    mul_nonneg hterm2_coef.le (sq_nonneg _)
  have hdiff_nn : 0 ≤ r i₁ - T / (m : ℝ) := by
    have hle : T ≤ (m : ℝ) * r i₁ := by
      calc T = ∑ k : Fin m, r k := rfl
        _ ≤ ∑ _k : Fin m, r i₁ := Finset.sum_le_sum fun k _ => hi₁ k
        _ = (m : ℝ) * r i₁ := by simp
    have hdiv : T / (m : ℝ) ≤ r i₁ := (div_le_iff₀ hm_pos).mpr (by linarith)
    linarith
  have hterm3_nn : 0 ≤ ((m : ℝ) * α - 1) * u 0 * (r i₁ - T / (m : ℝ)) :=
    mul_nonneg (mul_nonneg (by linarith) (hu_pos 0).le) hdiff_nn
  have hdiff0 : r i₁ - T / (m : ℝ) = 0 := by
    have hmul0 : ((m : ℝ) * α - 1) * u 0 * (r i₁ - T / (m : ℝ)) = 0 := by linarith
    exact (mul_eq_zero.mp hmul0).resolve_left (mul_pos (by linarith) (hu_pos 0)).ne'
  have humb : ∀ k : Fin m, r k = r i₁ := by
    have hsum0 : ∑ k : Fin m, (r i₁ - r k) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hTeq : T = (m : ℝ) * r i₁ := by
        have := (div_eq_iff hm_pos.ne').mp (show T / (m : ℝ) = r i₁ by linarith); linarith
      dsimp only [T] at hTeq; linarith
    intro k
    have hk0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sub_nonneg.mpr (hi₁ j)).mp hsum0 k (Finset.mem_univ k)
    linarith
  have hu1_i₁ : u1 i₁ = 0 := by
    have hmul0 : ((m : ℝ) - 1) / ((m : ℝ) ^ 2 * α) * (2 * (m : ℝ) * α - 1) * (u1 i₁) ^ 2 = 0 := by linarith
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hmul0).resolve_left hterm2_coef.ne')
  refine ⟨⟨r i₁, hr i₁, humb⟩, fun k => ?_⟩
  by_cases hki : k = i₁
  · subst hki; exact hu1_i₁
  · exact hu1_max_zero k (humb k) hki

/-- Explicit pinching threshold: for `2 ≤ m` and `1 / 2 < α`, there exists `ε > 0` such that at any
point `x ∈ 𝕊^m` whose principal radii `r_i` satisfy `|r_i - r₀| < ε * r₀` (`r₀ > 0`), we have
`0 ≤ bcdOp α (-2 * α) h Z x`. (Handles both `m ≥ 3` and `m = 2`!) -/
private lemma bcdOp_neg_two_nonneg_of_pinched {m : ℕ} (hm : 2 ≤ m) {α : ℝ} (hα : 1 / 2 < α) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ {L : ConvexBody (E (m + 1))} (_hL_int : HasOriginInInterior L)
        (_hL_sm : L.IsSmoothStrictlyConvex)
        (_hK_eq : ∀ u : Sphere (m + 1), L.gaussCurvature u = (L.innerSupportFun u.1) ^ α⁻¹)
        {r₀ : ℝ} (_hr₀ : 0 < r₀) {r : Fin m → ℝ} (_hr : ∀ i, 0 < r i)
        (_hdiag : ∀ i : Fin m,
          fderiv ℝ (∇ (gnomonicSupportFn L (LinearIsometryEquiv.refl ℝ (E (m + 1))))) 0
            (EuclideanSpace.single i 1) = r i • EuclideanSpace.single i 1)
        (_hpinch : ∀ i : Fin m, |r i - r₀| < ε * r₀),
        0 ≤ bcdOp α (-2 * α) L.innerSupportFun (bcdZ m α L.innerSupportFun) (northPoleVec m) := by
  have hα_pos : 0 < α := by linarith
  by_cases hm3 : 3 ≤ m
  · -- Case `m ≥ 3`: `(m - 1) * α - 1 > 0`, so `2 α² (m - T / r_k) + (m - 1) α - 1 ≥ 0` when `ε` is small!
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hgap : 0 < ((m : ℝ) - 1) * α - 1 := by
      have : (3 : ℝ) ≤ m := Nat.ofNat_le_cast.mpr hm3; nlinarith
    let ε : ℝ := min (1 / 2) ((((m : ℝ) - 1) * α - 1) / (8 * (m : ℝ) * α ^ 2))
    have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos hgap (by positivity))
    refine ⟨ε, hε_pos, fun {L} hL_int hL_sm hK_eq {r₀} hr₀ {r} hr hdiag hpinch => ?_⟩
    obtain ⟨hu3_symm, hEq1, _, heval_neg, _⟩ :=
      bcdOp_bcdZ_at_northPole hL_int hL_sm hα_pos hK_eq hr hdiag
    rw [heval_neg]
    set u := gnomonicSupportFn L (LinearIsometryEquiv.refl ℝ (E (m + 1)))
    set e : Fin m → E m := fun i => EuclideanSpace.single i 1
    set u1 : Fin m → ℝ := fun i => fderiv ℝ u 0 (e i)
    set u3 : Fin m → Fin m → Fin m → ℝ := fun i j k =>
      fderiv ℝ (fun y => fderiv ℝ (fderiv ℝ u) y (e i) (e j)) 0 (e k)
    set T : ℝ := ∑ k : Fin m, r k
    have htri_nn : 0 ≤ α * (u 0) ^ 2 *
        ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, (r i)⁻¹ * (r j)⁻¹ * (u3 i j k) ^ 2 :=
      mul_nonneg (mul_nonneg hα_pos.le (sq_nonneg _))
        (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ =>
          mul_nonneg (mul_nonneg (inv_nonneg.mpr (hr i).le) (inv_nonneg.mpr (hr j).le)) (sq_nonneg _))
    have hcoef_nn : ∀ k : Fin m, 0 ≤ -2 * α * T * (r k)⁻¹ + (2 * (m : ℝ) * α + (m : ℝ) - 1 - α⁻¹) := fun k => by
      have hε_half : ε ≤ 1 / 2 := min_le_left _ _
      have hε_gap : ε ≤ (((m : ℝ) - 1) * α - 1) / (8 * (m : ℝ) * α ^ 2) := min_le_right _ _
      have hrk_low : (1 / 2 : ℝ) * r₀ < r k := by
        have := (abs_lt.mp (hpinch k)).1; nlinarith
      have hT_sub : T - (m : ℝ) * r k ≤ 2 * (m : ℝ) * ε * r₀ := by
        have h1 : T - (m : ℝ) * r k = ∑ i : Fin m, (r i - r k) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [h1]
        calc ∑ i : Fin m, (r i - r k) ≤ ∑ _i : Fin m, (2 * ε * r₀) := Finset.sum_le_sum fun i _ => by
              have h1 := (abs_lt.mp (hpinch i)).2
              have h2 := (abs_lt.mp (hpinch k)).1
              linarith
          _ = 2 * (m : ℝ) * ε * r₀ := by simp; ring
      have hdiv_le : T / r k - (m : ℝ) ≤ 4 * (m : ℝ) * ε := by
        have h1 : (T - (m : ℝ) * r k) / r k ≤ (2 * (m : ℝ) * ε * r₀) / ((1 / 2 : ℝ) * r₀) := by
          calc (T - (m : ℝ) * r k) / r k ≤ (2 * (m : ℝ) * ε * r₀) / r k :=
                div_le_div_of_nonneg_right hT_sub (hr k).le
            _ ≤ (2 * (m : ℝ) * ε * r₀) / ((1 / 2 : ℝ) * r₀) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) hrk_low.le
        have h2 : (T - (m : ℝ) * r k) / r k = T / r k - (m : ℝ) := by field_simp [(hr k).ne']
        have h3 : (2 * (m : ℝ) * ε * r₀) / ((1 / 2 : ℝ) * r₀) = 4 * (m : ℝ) * ε := by field_simp [hr₀.ne']; ring
        linarith
      have hbound : 8 * (m : ℝ) * α ^ 2 * ε ≤ ((m : ℝ) - 1) * α - 1 := by
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * (m : ℝ) * α ^ 2)).mp hε_gap; linarith
      have hident : -2 * α * T * (r k)⁻¹ + (2 * (m : ℝ) * α + (m : ℝ) - 1 - α⁻¹) =
          α⁻¹ * ((((m : ℝ) - 1) * α - 1) - 2 * α ^ 2 * (T / r k - (m : ℝ))) := by
        field_simp [hα_pos.ne', (hr k).ne']; ring
      rw [hident]
      exact mul_nonneg (inv_nonneg.mpr hα_pos.le) (by nlinarith)
    have hsum_nn : 0 ≤ -2 * α * T * ∑ k : Fin m, (r k)⁻¹ * (u1 k) ^ 2 +
        (2 * (m : ℝ) * α + (m : ℝ) - 1 - α⁻¹) * ∑ k : Fin m, (u1 k) ^ 2 := by
      have heq : -2 * α * T * ∑ k : Fin m, (r k)⁻¹ * (u1 k) ^ 2 +
          (2 * (m : ℝ) * α + (m : ℝ) - 1 - α⁻¹) * ∑ k : Fin m, (u1 k) ^ 2 =
          ∑ k : Fin m, (-2 * α * T * (r k)⁻¹ + (2 * (m : ℝ) * α + (m : ℝ) - 1 - α⁻¹)) * (u1 k) ^ 2 := by
        have h1 : -2 * α * T * ∑ k : Fin m, (r k)⁻¹ * (u1 k) ^ 2 =
            ∑ k : Fin m, (-2 * α * T) * ((r k)⁻¹ * (u1 k) ^ 2) := Finset.mul_sum ..
        have h2 : (2 * (m : ℝ) * α + (m : ℝ) - 1 - α⁻¹) * ∑ k : Fin m, (u1 k) ^ 2 =
            ∑ k : Fin m, (2 * (m : ℝ) * α + (m : ℝ) - 1 - α⁻¹) * (u1 k) ^ 2 := Finset.mul_sum ..
        rw [h1, h2, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [heq]
      exact Finset.sum_nonneg fun k _ => mul_nonneg (hcoef_nn k) (sq_nonneg _)
    linarith
  · -- Case `m = 2`: exact 2-variable positive definite quadratic form `P_q(x, y)` for `|q - 1| ≤ 4 ε`!
    have hm2 : m = 2 := by omega
    subst hm2
    let ε : ℝ := (1 / 8 : ℝ) * min 1 (min ((4 * α)⁻¹) ((2 * α + 12 * α ^ 2 + 1)⁻¹))
    have hε_pos : 0 < ε := mul_pos (by norm_num) (lt_min one_pos (lt_min (by positivity) (by positivity)))
    refine ⟨ε, hε_pos, fun {L} hL_int hL_sm hK_eq {r₀} hr₀ {r} hr hdiag hpinch => ?_⟩
    obtain ⟨hu3_symm, hEq1, _, heval_neg, _⟩ :=
      bcdOp_bcdZ_at_northPole hL_int hL_sm hα_pos hK_eq hr hdiag
    rw [heval_neg]
    set u := gnomonicSupportFn L (LinearIsometryEquiv.refl ℝ (E (2 + 1)))
    set e : Fin 2 → E 2 := fun i => EuclideanSpace.single i 1
    set u1 : Fin 2 → ℝ := fun i => fderiv ℝ u 0 (e i)
    set u3 : Fin 2 → Fin 2 → Fin 2 → ℝ := fun i j k =>
      fderiv ℝ (fun y => fderiv ℝ (fderiv ℝ u) y (e i) (e j)) 0 (e k)
    set T : ℝ := ∑ k : Fin 2, r k
    have hu0_pos : 0 < u 0 := gnomonicSupportFn_pos_of_hasOriginInInterior hL_int _ 0
    -- For each `k : Fin 2` (with other index `j`), `P_q(x, y) ≥ 0`!
    have hPq : ∀ {q : ℝ} (x y : ℝ), |q - 1| ≤ 4 * ε →
        0 ≤ x ^ 2 + (1 + 2 * q) * y ^ 2 + (α - 1 + 2 * α ^ 2 * (1 - q)) * (x + y) ^ 2 := by
      intro q x y hq
      have h4ε1 : 4 * ε ≤ 1 / 2 := by
        have := min_le_left (1 : ℝ) (min ((4 * α)⁻¹) ((2 * α + 12 * α ^ 2 + 1)⁻¹))
        dsimp only [ε]; linarith
      have h4ε2 : 4 * ε ≤ (1 / 2 : ℝ) * (4 * α)⁻¹ := by
        have := (min_le_right (1 : ℝ) _).trans (min_le_left ((4 * α)⁻¹) ((2 * α + 12 * α ^ 2 + 1)⁻¹))
        dsimp only [ε]; linarith
      have h4ε3 : 4 * ε ≤ (1 / 2 : ℝ) * (2 * α + 12 * α ^ 2 + 1)⁻¹ := by
        have := (min_le_right (1 : ℝ) _).trans (min_le_right ((4 * α)⁻¹) ((2 * α + 12 * α ^ 2 + 1)⁻¹))
        dsimp only [ε]; linarith
      set d : ℝ := q - 1
      have hd_le : |d| ≤ 4 * ε := hq
      have hd1 : |d| ≤ 1 := by linarith
      have hAq_pos : 0 < α - 2 * α ^ 2 * d := by
        have h1 : 2 * α ^ 2 * |d| ≤ α / 4 := by
          calc 2 * α ^ 2 * |d| ≤ 2 * α ^ 2 * ((1 / 2 : ℝ) * (4 * α)⁻¹) :=
                mul_le_mul_of_nonneg_left (hd_le.trans h4ε2) (by positivity)
            _ = α / 4 := by field_simp [hα_pos.ne']
        have hd_ub : d ≤ |d| := le_abs_self d
        nlinarith
      set A : ℝ := α - 2 * α ^ 2 * d
      set B : ℝ := α - 1 - 2 * α ^ 2 * d
      set C : ℝ := α + 2 * (1 + d) - 2 * α ^ 2 * d
      have hD_pos : 0 < A * C - B ^ 2 := by
        have hD_id : A * C - B ^ 2 = (4 * α - 1) + 2 * d * (α - 4 * α ^ 2) - 4 * α ^ 2 * d ^ 2 := by
          dsimp only [A, B, C]; ring
        rw [hD_id]
        have hdsq : d ^ 2 ≤ |d| := by
          rw [← sq_abs]; nlinarith [abs_nonneg d]
        have hlin : |2 * d * (α - 4 * α ^ 2)| ≤ (2 * α + 8 * α ^ 2) * |d| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          have htri : |α - 4 * α ^ 2| ≤ α + 4 * α ^ 2 := by
            calc |α - 4 * α ^ 2| ≤ |α| + |4 * α ^ 2| := abs_sub _ _
              _ = α + 4 * α ^ 2 := by rw [abs_of_pos hα_pos, abs_of_nonneg (by positivity)]
          nlinarith [abs_nonneg d]
        have hbound : (2 * α + 12 * α ^ 2) * |d| ≤ 1 / 2 := by
          calc (2 * α + 12 * α ^ 2) * |d| ≤ (2 * α + 12 * α ^ 2 + 1) * |d| := by nlinarith [abs_nonneg d]
            _ ≤ (2 * α + 12 * α ^ 2 + 1) * ((1 / 2 : ℝ) * (2 * α + 12 * α ^ 2 + 1)⁻¹) :=
                mul_le_mul_of_nonneg_left (hd_le.trans h4ε3) (by positivity)
            _ = 1 / 2 := by field_simp [(by positivity : (0 : ℝ) < 2 * α + 12 * α ^ 2 + 1).ne']
        have hlo := (abs_le.mp hlin).1
        nlinarith
      have hquad_id : x ^ 2 + (1 + 2 * q) * y ^ 2 + (α - 1 + 2 * α ^ 2 * (1 - q)) * (x + y) ^ 2 =
          A * (x + B / A * y) ^ 2 + (A * C - B ^ 2) / A * y ^ 2 := by
        have hq_eq : q = 1 + d := by dsimp only [d]; ring
        have h1 : A * (x + B / A * y) ^ 2 + (A * C - B ^ 2) / A * y ^ 2 =
            A * x ^ 2 + 2 * B * x * y + C * y ^ 2 := by
          field_simp [hAq_pos.ne']; ring
        rw [h1, hq_eq]; dsimp only [A, B, C]; ring
      rw [hquad_id]
      exact add_nonneg (mul_nonneg hAq_pos.le (sq_nonneg _))
        (mul_nonneg (div_nonneg hD_pos.le hAq_pos.le) (sq_nonneg _))
    -- Check `|r 1 / r 0 - 1| ≤ 4 * ε` and `|r 0 / r 1 - 1| ≤ 4 * ε`!
    have hq_bound : ∀ a b : Fin 2, |r a / r b - 1| ≤ 4 * ε := fun a b => by
      have hε_half : ε ≤ 1 / 2 := by
        have := min_le_left (1 : ℝ) (min ((4 * α)⁻¹) ((2 * α + 12 * α ^ 2 + 1)⁻¹))
        dsimp only [ε]; linarith
      have hrb_low : (1 / 2 : ℝ) * r₀ < r b := by have := (abs_lt.mp (hpinch b)).1; nlinarith
      have hdiff : |r a - r b| ≤ 2 * ε * r₀ := by
        calc |r a - r b| = |(r a - r₀) - (r b - r₀)| := by congr 1; ring
          _ ≤ |r a - r₀| + |r b - r₀| := abs_sub _ _
          _ ≤ ε * r₀ + ε * r₀ := add_le_add (hpinch a).le (hpinch b).le
          _ = 2 * ε * r₀ := by ring
      rw [show r a / r b - 1 = (r a - r b) / r b by field_simp [(hr b).ne'],
        abs_div, abs_of_pos (hr b)]
      calc |r a - r b| / r b ≤ (2 * ε * r₀) / ((1 / 2 : ℝ) * r₀) :=
            (div_le_div_of_nonneg_right hdiff (hr b).le).trans
              (div_le_div_of_nonneg_left (by positivity) (by positivity) hrb_low.le)
        _ = 4 * ε := by field_simp [hr₀.ne']; ring
    -- Apply `hPq` to `(k = 0)` and `(k = 1)` and match the full `Fin 2` sum identically!
    have hP0 := hPq ((r 0)⁻¹ * u3 0 0 0) ((r 1)⁻¹ * u3 1 1 0) (hq_bound 1 0)
    have hP1 := hPq ((r 1)⁻¹ * u3 1 1 1) ((r 0)⁻¹ * u3 0 0 1) (hq_bound 0 1)
    have hu1_0 : u1 0 = -α * u 0 * ((r 0)⁻¹ * u3 0 0 0 + (r 1)⁻¹ * u3 1 1 0) := by
      have h := hEq1 0; rw [Fin.sum_univ_two] at h
      field_simp [hα_pos.ne', hu0_pos.ne'] at h ⊢; linarith
    have hu1_1 : u1 1 = -α * u 0 * ((r 1)⁻¹ * u3 1 1 1 + (r 0)⁻¹ * u3 0 0 1) := by
      have h := hEq1 1; rw [Fin.sum_univ_two] at h
      field_simp [hα_pos.ne', hu0_pos.ne'] at h ⊢; linarith
    have hsym_010 : u3 0 1 0 = u3 0 0 1 := (hu3_symm 0 1 0).2
    have hsym_100 : u3 1 0 0 = u3 0 0 1 := ((hu3_symm 1 0 0).1).trans hsym_010
    have hsym_101 : u3 1 0 1 = u3 1 1 0 := (hu3_symm 1 0 1).2
    have hsym_011 : u3 0 1 1 = u3 1 1 0 := ((hu3_symm 0 1 1).1).trans hsym_101
    have hfull_eq :
        α * (u 0) ^ 2 * ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, (r i)⁻¹ * (r j)⁻¹ * (u3 i j k) ^ 2 -
        2 * α * T * ∑ k : Fin 2, (r k)⁻¹ * (u1 k) ^ 2 +
        (2 * ((2 : ℕ) : ℝ) * α + ((2 : ℕ) : ℝ) - 1 - α⁻¹) * ∑ k : Fin 2, (u1 k) ^ 2 =
        α * (u 0) ^ 2 * (
          (((r 0)⁻¹ * u3 0 0 0) ^ 2 + (1 + 2 * (r 1 / r 0)) * ((r 1)⁻¹ * u3 1 1 0) ^ 2 +
            (α - 1 + 2 * α ^ 2 * (1 - r 1 / r 0)) * ((r 0)⁻¹ * u3 0 0 0 + (r 1)⁻¹ * u3 1 1 0) ^ 2) +
          (((r 1)⁻¹ * u3 1 1 1) ^ 2 + (1 + 2 * (r 0 / r 1)) * ((r 0)⁻¹ * u3 0 0 1) ^ 2 +
            (α - 1 + 2 * α ^ 2 * (1 - r 0 / r 1)) * ((r 1)⁻¹ * u3 1 1 1 + (r 0)⁻¹ * u3 0 0 1) ^ 2)) := by
      simp only [Fin.sum_univ_two, T, Nat.cast_ofNat]
      rw [hu1_0, hu1_1, hsym_010, hsym_100, hsym_101, hsym_011]
      field_simp [hα_pos.ne', (hr 0).ne', (hr 1).ne']; ring
    rw [hfull_eq]
    exact mul_nonneg (mul_nonneg hα_pos.le (sq_nonneg _)) (add_nonneg hP0 hP1)

/-- Near any umbilic point `x₀ ∈ 𝕊^m` (`r_k = r₀` for all `k`), `bcdOp α (-2 * α) h Z ≥ 0` holds
on a small gnomonic ball `ball 0 δ` around `x₀`. -/
private lemma bcdOp_neg_two_nonneg_near_umbilic {m : ℕ} (hm : 2 ≤ m) {α : ℝ} (hα : 1 / 2 < α)
    {L : ConvexBody (E (m + 1))} (hL_int : HasOriginInInterior L)
    (hL_sm : L.IsSmoothStrictlyConvex)
    (hK_eq : ∀ u : Sphere (m + 1), L.gaussCurvature u = (L.innerSupportFun u.1) ^ α⁻¹)
    (Q₀ : E (m + 1) ≃ₗᵢ[ℝ] E (m + 1)) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (humb : ∀ i : Fin m,
      fderiv ℝ (∇ (gnomonicSupportFn L Q₀)) 0 (EuclideanSpace.single i 1) =
        r₀ • EuclideanSpace.single i 1) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ y ∈ Metric.ball (0 : E m) δ,
        0 ≤ bcdOp α (-2 * α) L.innerSupportFun (bcdZ m α L.innerSupportFun) (Q₀ (gnomonicSphere y).1) := by
  obtain ⟨ε, hε_pos, hpinch_lem⟩ := bcdOp_neg_two_nonneg_of_pinched hm hα
  -- Consider `M(z) = fderiv (∇ h) z + r₀ • P_z`, which is continuous on `{0}ᶜ` and equals `r₀ • Id` at `x₀ = Q₀ (northPoleVec m)`!
  let x₀ : E (m + 1) := Q₀ (northPoleVec m)
  have hx₀_norm : ‖x₀‖ = 1 := by dsimp only [x₀]; rw [Q₀.norm_map, norm_northPoleVec]
  have hx₀_ne : x₀ ≠ 0 := norm_pos_iff.mp (by rw [hx₀_norm]; exact one_pos)
  let M : E (m + 1) → (E (m + 1) →L[ℝ] E (m + 1)) := fun z =>
    fderiv ℝ (∇ L.innerSupportFun) z + (r₀ / ‖z‖ ^ 2) • ContinuousLinearMap.smulRight (innerSL ℝ z) z
  have hM_x₀ : M x₀ = r₀ • ContinuousLinearMap.id ℝ (E (m + 1)) := by
    obtain ⟨hsupp, _, hL'_sm, _, _, _, hgnom⟩ := orthRotate_props hL_int hL_sm Q₀
    set L' := linearImage (Q₀.symm : E (m + 1) →ₗ[ℝ] E (m + 1)) L
    have hnp_ne : northPoleVec m ≠ 0 := norm_pos_iff.mp (by rw [norm_northPoleVec]; exact one_pos)
    have hh_hom : ∀ z (t : ℝ), 0 ≤ t → L'.innerSupportFun (t • z) = t * L'.innerSupportFun z :=
      fun z _ ht => L'.innerSupportFun_smul_of_nonneg z ht
    have hkill' := ConvexBody.fderiv_gradient_self (ConvexBody.isC2Plus_iff.mp hL'_sm.isC2Plus).1 hh_hom hnp_ne
    have hsymm' := ConvexBody.inner_fderiv_gradient_symm (ConvexBody.isC2Plus_iff.mp hL'_sm.isC2Plus).1 hnp_ne
    have hdiag' : ∀ i : Fin m,
        fderiv ℝ (∇ (gnomonicSupportFn L' (LinearIsometryEquiv.refl ℝ (E (m + 1))))) 0
          (EuclideanSpace.single i 1) = r₀ • EuclideanSpace.single i 1 := by
      rw [hgnom]; exact humb
    -- Check `fderiv (∇ L'.innerSupportFun) (northPoleVec m) v = r₀ • (v - v_last • northPoleVec m)`.
    let u := gnomonicSupportFn L' (LinearIsometryEquiv.refl ℝ (E (m + 1)))
    have hu_eq : u = fun y => L'.innerSupportFun (gnomonicLift y) := funext fun y => by
      dsimp only [u, gnomonicSupportFn]; exact supportFn_eq_innerSupportFun L' _
    have hgrad_u : ∀ y : E m, ∇ u y = gnomonicProj m (∇ L'.innerSupportFun (gnomonicLift y)) := fun y => by
      have hd := ((ConvexBody.isC2Plus_iff.mp hL'_sm.isC2Plus).1.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds
        (gnomonicLift_ne_zero y))).differentiableAt (by norm_num)
      have hfd : HasFDerivAt u ((fderiv ℝ L'.innerSupportFun (gnomonicLift y)).comp
          (gnomonicEmbed m).toContinuousLinearMap) y := by
        rw [hu_eq]; exact hd.hasFDerivAt.comp y (hasFDerivAt_gnomonicLift y)
      have hgr : HasGradientAt u (gnomonicProj m (∇ L'.innerSupportFun (gnomonicLift y))) y := by
        rw [hasGradientAt_iff_hasFDerivAt]
        convert hfd using 1; ext v
        simp only [toDual_apply_apply, ContinuousLinearMap.comp_apply,
          LinearIsometry.coe_toContinuousLinearMap, ← inner_gnomonicEmbed_right]
        rw [hd.hasGradientAt.hasFDerivAt.fderiv]; rfl
      exact hgr.gradient
    have hgr_diff : DifferentiableAt ℝ (∇ L'.innerSupportFun) (northPoleVec m) := by
      have h1 : ContDiffOn ℝ 1 (∇ L'.innerSupportFun) ({0}ᶜ : Set (E (m + 1))) :=
        (toDual ℝ (E (m + 1))).symm.contDiff.comp_contDiffOn
          ((ConvexBody.isC2Plus_iff.mp hL'_sm.isC2Plus).1.fderiv_of_isOpen isClosed_singleton.isOpen_compl le_rfl)
      exact (h1.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hnp_ne)).differentiableAt one_ne_zero
    have hhess_u : fderiv ℝ (∇ u) 0 =
        (gnomonicProj m).toContinuousLinearMap.comp
          ((fderiv ℝ (∇ L'.innerSupportFun) (northPoleVec m)).comp (gnomonicEmbed m).toContinuousLinearMap) := by
      rw [show ∇ u = fun y => gnomonicProj m (∇ L'.innerSupportFun (gnomonicLift y)) from funext hgrad_u]
      have hgr0 : HasFDerivAt (∇ L'.innerSupportFun) (fderiv ℝ (∇ L'.innerSupportFun) (northPoleVec m))
          (gnomonicLift (0 : E m)) := by simpa [gnomonicLift] using hgr_diff.hasFDerivAt
      exact ((gnomonicProj m).toContinuousLinearMap.hasFDerivAt.comp 0
        (hgr0.comp 0 (hasFDerivAt_gnomonicLift 0))).fderiv
    let b0 := EuclideanSpace.basisFun (Fin (m + 1)) ℝ
    have hHb : ∀ i : Fin m,
        fderiv ℝ (∇ L'.innerSupportFun) (northPoleVec m) (b0 i.castSucc) = r₀ • b0 i.castSucc := fun i => by
      have hlast : (fderiv ℝ (∇ L'.innerSupportFun) (northPoleVec m) (b0 i.castSucc)) (Fin.last m) = 0 := by
        have h1 : ⟪northPoleVec m, fderiv ℝ (∇ L'.innerSupportFun) (northPoleVec m) (b0 i.castSucc)⟫ = 0 := by
          rw [← hsymm', hkill', inner_zero_left]
        simpa [northPoleVec, EuclideanSpace.inner_single_left] using h1
      have hbi : gnomonicEmbed m (EuclideanSpace.single i (1 : ℝ)) = b0 i.castSucc := by
        ext j; refine Fin.lastCases ?_ (fun k => ?_) j
        · simp [b0, (Fin.castSucc_ne_last i).symm]
        · simp [b0]
      have hproj : gnomonicProj m (fderiv ℝ (∇ L'.innerSupportFun) (northPoleVec m) (b0 i.castSucc)) =
          r₀ • EuclideanSpace.single i (1 : ℝ) := by
        have h1 := hdiag' i; rw [show gnomonicSupportFn L' (LinearIsometryEquiv.refl ℝ (E (m + 1))) = u from rfl,
          hhess_u] at h1
        simpa [hbi] using h1
      ext j; refine Fin.lastCases ?_ (fun k => ?_) j
      · rw [hlast]; simp [b0, (Fin.castSucc_ne_last i).symm]
      · have hk := congrArg (fun z : E m => z k) hproj
        simpa [gnomonicProj, Fin.init, b0] using hk
    have hH'_eq : ∀ w : E (m + 1),
        fderiv ℝ (∇ L'.innerSupportFun) (northPoleVec m) w + r₀ • (⟪northPoleVec m, w⟫ • northPoleVec m) = r₀ • w := fun w => by
      have hw_exp : w = (∑ i : Fin m, w i.castSucc • b0 i.castSucc) + w (Fin.last m) • northPoleVec m := by
        ext j; refine Fin.lastCases ?_ (fun k => ?_) j
        · simp [b0, northPoleVec, Fin.castSucc_ne_last]
        · simp [b0, northPoleVec, Pi.single_apply]
      have hin : ⟪northPoleVec m, w⟫ = w (Fin.last m) := by
        simp [northPoleVec]
      have h1 : fderiv ℝ (∇ L'.innerSupportFun) (northPoleVec m) w =
          r₀ • ∑ i : Fin m, w i.castSucc • b0 i.castSucc := by
        conv_lhs => rw [hw_exp]
        rw [map_add, map_sum, map_smul, hkill', smul_zero, add_zero, Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hHb i, smul_comm]
      rw [h1, hin, ← smul_add, ← hw_exp]
    -- Conjugate back by `Q₀`!
    have hgrad_Q : ∀ z ≠ 0, ∇ L'.innerSupportFun z = Q₀.symm (∇ L.innerSupportFun (Q₀ z)) := fun z hz => by
      have hQz : Q₀ z ≠ 0 := fun h0 => hz (by simpa using congrArg Q₀.symm h0)
      have hd := ((ConvexBody.isC2Plus_iff.mp hL_sm.isC2Plus).1.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hQz)).differentiableAt (by norm_num)
      have hfd := hd.hasGradientAt.hasFDerivAt.comp z Q₀.toContinuousLinearMap.hasFDerivAt
      have hgr : HasGradientAt L'.innerSupportFun (Q₀.symm (∇ L.innerSupportFun (Q₀ z))) z := by
        rw [hasGradientAt_iff_hasFDerivAt, show L'.innerSupportFun = fun w => L.innerSupportFun (Q₀ w) from funext hsupp]
        refine hfd.congr_fderiv ?_; ext v
        simp only [toDual_apply_apply, ContinuousLinearMap.comp_apply]
        change ⟪∇ L.innerSupportFun (Q₀ z), Q₀ v⟫ = ⟪Q₀.symm (∇ L.innerSupportFun (Q₀ z)), v⟫
        conv_rhs => rw [← Q₀.inner_map_map, Q₀.apply_symm_apply]
      exact hgr.gradient
    have hhess_Q : fderiv ℝ (∇ L'.innerSupportFun) (northPoleVec m) =
        Q₀.symm.toContinuousLinearMap.comp
          ((fderiv ℝ (∇ L.innerSupportFun) x₀).comp Q₀.toContinuousLinearMap) := by
      have hgd : DifferentiableAt ℝ (∇ L.innerSupportFun) x₀ := by
        have h1 : ContDiffOn ℝ 1 (∇ L.innerSupportFun) ({0}ᶜ : Set (E (m + 1))) :=
          (toDual ℝ (E (m + 1))).symm.contDiff.comp_contDiffOn
            ((ConvexBody.isC2Plus_iff.mp hL_sm.isC2Plus).1.fderiv_of_isOpen isClosed_singleton.isOpen_compl le_rfl)
        exact (h1.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hx₀_ne)).differentiableAt one_ne_zero
      have hev : ∇ L'.innerSupportFun =ᶠ[𝓝 (northPoleVec m)] fun w => Q₀.symm (∇ L.innerSupportFun (Q₀ w)) :=
        Filter.eventually_of_mem (isClosed_singleton.isOpen_compl.mem_nhds hnp_ne) fun w hw => hgrad_Q w hw
      rw [hev.fderiv_eq]
      exact (Q₀.symm.toContinuousLinearMap.hasFDerivAt.comp (northPoleVec m)
        (hgd.hasFDerivAt.comp (northPoleVec m) Q₀.toContinuousLinearMap.hasFDerivAt)).fderiv
    refine ContinuousLinearMap.ext fun v => ?_
    dsimp only [M]
    rw [clm_add_apply, clm_smul_apply, clm_smul_apply, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply, ContinuousLinearMap.id_apply, hx₀_norm, one_pow, div_one]
    have h1 := congrArg Q₀ (hH'_eq (Q₀.symm v))
    rw [hhess_Q, map_add, map_smul, map_smul, map_smul, Q₀.apply_symm_apply] at h1
    simp only [ContinuousLinearMap.comp_apply] at h1
    change Q₀ (Q₀.symm (fderiv ℝ (∇ L.innerSupportFun) x₀ (Q₀ (Q₀.symm v)))) +
      r₀ • (⟪northPoleVec m, Q₀.symm v⟫ • Q₀ (northPoleVec m)) = r₀ • v at h1
    rw [Q₀.apply_symm_apply, Q₀.apply_symm_apply, ← Q₀.inner_map_map, Q₀.apply_symm_apply] at h1
    exact h1
  -- Continuity of `y ↦ M (Q₀ (gnomonicSphere y).1)` at `y = 0` gives `δ > 0`!
  have hM_cont : Continuous (fun y : E m => M (Q₀ (gnomonicSphere y).1)) := by
    have hsph_cont : Continuous (fun y : E m => (gnomonicSphere y).1) :=
      ((continuous_norm.comp (contDiff_gnomonicLift m).continuous).inv₀
        fun y => (norm_gnomonicLift_pos y).ne').smul (contDiff_gnomonicLift m).continuous
    have hQ_cont : Continuous (fun y : E m => Q₀ (gnomonicSphere y).1) := Q₀.continuous.comp hsph_cont
    have hQ_ne : ∀ y : E m, Q₀ (gnomonicSphere y).1 ≠ 0 := fun y h0 =>
      (norm_pos_iff.mp (by rw [mem_sphere_zero_iff_norm.mp (gnomonicSphere y).2]; exact one_pos))
        (by simpa using congrArg Q₀.symm h0)
    have hfd_cont : ContinuousOn (fderiv ℝ (∇ L.innerSupportFun)) ({0}ᶜ : Set (E (m + 1))) := by
      have h1 : ContDiffOn ℝ 1 (∇ L.innerSupportFun) ({0}ᶜ : Set (E (m + 1))) :=
        (toDual ℝ (E (m + 1))).symm.contDiff.comp_contDiffOn
          ((ConvexBody.isC2Plus_iff.mp hL_sm.isC2Plus).1.fderiv_of_isOpen isClosed_singleton.isOpen_compl le_rfl)
      exact h1.continuousOn_fderiv_of_isOpen isClosed_singleton.isOpen_compl le_rfl
    have h1 : Continuous (fun y : E m => fderiv ℝ (∇ L.innerSupportFun) (Q₀ (gnomonicSphere y).1)) :=
      hfd_cont.comp_continuous hQ_cont hQ_ne
    have h2 : Continuous (fun y : E m =>
        (r₀ / ‖Q₀ (gnomonicSphere y).1‖ ^ 2) •
          ContinuousLinearMap.smulRight (innerSL ℝ (Q₀ (gnomonicSphere y).1)) (Q₀ (gnomonicSphere y).1)) := by
      have hnorm1 : ∀ y : E m, ‖Q₀ (gnomonicSphere y).1‖ = 1 := fun y => by
        rw [Q₀.norm_map]; exact mem_sphere_zero_iff_norm.mp (gnomonicSphere y).2
      have heq : (fun y : E m =>
          (r₀ / ‖Q₀ (gnomonicSphere y).1‖ ^ 2) •
            ContinuousLinearMap.smulRight (innerSL ℝ (Q₀ (gnomonicSphere y).1)) (Q₀ (gnomonicSphere y).1)) =
          fun y => r₀ • ContinuousLinearMap.smulRight (innerSL ℝ (Q₀ (gnomonicSphere y).1)) (Q₀ (gnomonicSphere y).1) :=
        funext fun y => by rw [hnorm1 y, one_pow, div_one]
      rw [heq]
      refine Continuous.const_smul ?_ r₀
      exact ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ (E (m + 1)) (E (m + 1))).continuous.comp
        ((innerSL ℝ (E := E (m + 1))).continuous.comp hQ_cont)).clm_apply hQ_cont
    exact h1.add h2
  have hM0 : M (Q₀ (gnomonicSphere (0 : E m)).1) = r₀ • ContinuousLinearMap.id ℝ (E (m + 1)) := by
    have hsph0 : (gnomonicSphere (0 : E m)).1 = northPoleVec m := by
      simp [gnomonicSphere, gnomonicLift, norm_northPoleVec]
    rw [hsph0]; exact hM_x₀
  have hopen : IsOpen {y : E m | ‖M (Q₀ (gnomonicSphere y).1) - r₀ • ContinuousLinearMap.id ℝ (E (m + 1))‖ < ε * r₀} :=
    isOpen_lt (continuous_norm.comp (hM_cont.sub continuous_const)) continuous_const
  have h0_mem : (0 : E m) ∈ {y : E m | ‖M (Q₀ (gnomonicSphere y).1) - r₀ • ContinuousLinearMap.id ℝ (E (m + 1))‖ < ε * r₀} := by
    change ‖M (Q₀ (gnomonicSphere (0 : E m)).1) - r₀ • ContinuousLinearMap.id ℝ (E (m + 1))‖ < ε * r₀
    rw [hM0, sub_self, norm_zero]; exact mul_pos hε_pos hr₀
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen 0 h0_mem
  refine ⟨δ, hδ, fun y hy => ?_⟩
  have hclose : ‖M (Q₀ (gnomonicSphere y).1) - r₀ • ContinuousLinearMap.id ℝ (E (m + 1))‖ < ε * r₀ := hball hy
  let x : Sphere (m + 1) := sphereHomeomorphOfLinearIsometryEquiv Q₀ (gnomonicSphere y)
  obtain ⟨Q, r, hQ_np, hr_pos, hdiag⟩ := exists_orth_diag_hessian hL_sm.isC2Plus x
  obtain ⟨hsupp, hL'_int, hL'_sm, hK'_eq, hZ'_eq, _, hgnom⟩ := orthRotate_props hL_int hL_sm Q
  set L' := linearImage (Q.symm : E (m + 1) →ₗ[ℝ] E (m + 1)) L
  have hnp_ne : northPoleVec m ≠ 0 := norm_pos_iff.mp (by rw [norm_northPoleVec]; exact one_pos)
  have hK'_sol : ∀ u : Sphere (m + 1), L'.gaussCurvature u = (L'.innerSupportFun u.1) ^ α⁻¹ := fun u => by
    rw [hK'_eq u, hK_eq _, hsupp u.1]; rfl
  have hdiag' : ∀ i : Fin m,
      fderiv ℝ (∇ (gnomonicSupportFn L' (LinearIsometryEquiv.refl ℝ (E (m + 1))))) 0
        (EuclideanSpace.single i 1) = r i • EuclideanSpace.single i 1 := by
    rw [hgnom]; exact hdiag
  -- Show `|r i - r₀| < ε * r₀` for every `i : Fin m`!
  have hpinch_y : ∀ i : Fin m, |r i - r₀| < ε * r₀ := fun i => by
    let v : E (m + 1) := Q (gnomonicEmbed m (EuclideanSpace.single i 1))
    have hv_norm : ‖v‖ = 1 := by dsimp only [v]; rw [Q.norm_map, (gnomonicEmbed m).norm_map]; simp
    have hv_orth : ⟪x.1, v⟫ = 0 := by
      dsimp only [v]; rw [← hQ_np, Q.inner_map_map, real_inner_comm, inner_gnomonicEmbed_northPoleVec]
    have hri_eq : r i = ⟪fderiv ℝ (∇ L.innerSupportFun) x.1 v, v⟫ := by
      -- Pull back to `L'` at `northPoleVec m`!
      have hgrad_Q : ∀ z ≠ 0, ∇ L'.innerSupportFun z = Q.symm (∇ L.innerSupportFun (Q z)) := fun z hz => by
        have hQz : Q z ≠ 0 := fun h0 => hz (by simpa using congrArg Q.symm h0)
        have hd := ((ConvexBody.isC2Plus_iff.mp hL_sm.isC2Plus).1.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hQz)).differentiableAt (by norm_num)
        have hfd := hd.hasGradientAt.hasFDerivAt.comp z Q.toContinuousLinearMap.hasFDerivAt
        have hgr : HasGradientAt L'.innerSupportFun (Q.symm (∇ L.innerSupportFun (Q z))) z := by
          rw [hasGradientAt_iff_hasFDerivAt, show L'.innerSupportFun = fun w => L.innerSupportFun (Q w) from funext hsupp]
          refine hfd.congr_fderiv ?_; ext w
          simp only [toDual_apply_apply, ContinuousLinearMap.comp_apply]
          change ⟪∇ L.innerSupportFun (Q z), Q w⟫ = ⟪Q.symm (∇ L.innerSupportFun (Q z)), w⟫
          conv_rhs => rw [← Q.inner_map_map, Q.apply_symm_apply]
        exact hgr.gradient
      have hx_ne : x.1 ≠ 0 := norm_pos_iff.mp (by rw [mem_sphere_zero_iff_norm.mp x.2]; exact one_pos)
      have hhess_Q : fderiv ℝ (∇ L'.innerSupportFun) (northPoleVec m) =
          Q.symm.toContinuousLinearMap.comp
            ((fderiv ℝ (∇ L.innerSupportFun) x.1).comp Q.toContinuousLinearMap) := by
        have hgd : DifferentiableAt ℝ (∇ L.innerSupportFun) x.1 := by
          have h1 : ContDiffOn ℝ 1 (∇ L.innerSupportFun) ({0}ᶜ : Set (E (m + 1))) :=
            (toDual ℝ (E (m + 1))).symm.contDiff.comp_contDiffOn
              ((ConvexBody.isC2Plus_iff.mp hL_sm.isC2Plus).1.fderiv_of_isOpen isClosed_singleton.isOpen_compl le_rfl)
          exact (h1.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hx_ne)).differentiableAt one_ne_zero
        have hev : ∇ L'.innerSupportFun =ᶠ[𝓝 (northPoleVec m)] fun w => Q.symm (∇ L.innerSupportFun (Q w)) :=
          Filter.eventually_of_mem (isClosed_singleton.isOpen_compl.mem_nhds hnp_ne) fun w hw => hgrad_Q w hw
        rw [hev.fderiv_eq]
        have h1 : HasFDerivAt (∇ L.innerSupportFun) (fderiv ℝ (∇ L.innerSupportFun) x.1) (Q (northPoleVec m)) := by
          rw [hQ_np]; exact hgd.hasFDerivAt
        exact (Q.symm.toContinuousLinearMap.hasFDerivAt.comp (northPoleVec m)
          (h1.comp (northPoleVec m) Q.toContinuousLinearMap.hasFDerivAt)).fderiv
      let u' := gnomonicSupportFn L' (LinearIsometryEquiv.refl ℝ (E (m + 1)))
      have hu'_eq : u' = fun w => L'.innerSupportFun (gnomonicLift w) := funext fun w => by
        dsimp only [u', gnomonicSupportFn]; exact supportFn_eq_innerSupportFun L' _
      have hgrad_u' : ∀ w : E m, ∇ u' w = gnomonicProj m (∇ L'.innerSupportFun (gnomonicLift w)) := fun w => by
        have hd := ((ConvexBody.isC2Plus_iff.mp hL'_sm.isC2Plus).1.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds
          (gnomonicLift_ne_zero w))).differentiableAt (by norm_num)
        have hfd : HasFDerivAt u' ((fderiv ℝ L'.innerSupportFun (gnomonicLift w)).comp
            (gnomonicEmbed m).toContinuousLinearMap) w := by
          rw [hu'_eq]; exact hd.hasFDerivAt.comp w (hasFDerivAt_gnomonicLift w)
        have hgr : HasGradientAt u' (gnomonicProj m (∇ L'.innerSupportFun (gnomonicLift w))) w := by
          rw [hasGradientAt_iff_hasFDerivAt]
          convert hfd using 1; ext q
          simp only [toDual_apply_apply, ContinuousLinearMap.comp_apply,
            LinearIsometry.coe_toContinuousLinearMap, ← inner_gnomonicEmbed_right]
          rw [hd.hasGradientAt.hasFDerivAt.fderiv]; rfl
        exact hgr.gradient
      have hgd' : DifferentiableAt ℝ (∇ L'.innerSupportFun) (northPoleVec m) := by
        have h1 : ContDiffOn ℝ 1 (∇ L'.innerSupportFun) ({0}ᶜ : Set (E (m + 1))) :=
          (toDual ℝ (E (m + 1))).symm.contDiff.comp_contDiffOn
            ((ConvexBody.isC2Plus_iff.mp hL'_sm.isC2Plus).1.fderiv_of_isOpen isClosed_singleton.isOpen_compl le_rfl)
        exact (h1.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hnp_ne)).differentiableAt one_ne_zero
      have hhess_u' : fderiv ℝ (∇ u') 0 =
          (gnomonicProj m).toContinuousLinearMap.comp
            ((fderiv ℝ (∇ L'.innerSupportFun) (northPoleVec m)).comp (gnomonicEmbed m).toContinuousLinearMap) := by
        rw [show ∇ u' = fun w => gnomonicProj m (∇ L'.innerSupportFun (gnomonicLift w)) from funext hgrad_u']
        have hgr0 : HasFDerivAt (∇ L'.innerSupportFun) (fderiv ℝ (∇ L'.innerSupportFun) (northPoleVec m))
            (gnomonicLift (0 : E m)) := by simpa [gnomonicLift] using hgd'.hasFDerivAt
        exact ((gnomonicProj m).toContinuousLinearMap.hasFDerivAt.comp 0
          (hgr0.comp 0 (hasFDerivAt_gnomonicLift 0))).fderiv
      have h1 : r i = ⟪fderiv ℝ (∇ u') 0 (EuclideanSpace.single i 1), EuclideanSpace.single i 1⟫ := by
        rw [hdiag' i, real_inner_smul_left, real_inner_self_eq_norm_sq]; simp
      rw [h1, hhess_u', hhess_Q]
      simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
        LinearIsometry.coe_toContinuousLinearMap, ← inner_gnomonicEmbed_right]
      rw [← Q.inner_map_map]
      change ⟪Q (Q.symm (fderiv ℝ (∇ L.innerSupportFun) x.1 v)), v⟫ = _
      rw [Q.apply_symm_apply]
    have hdiff_inner : r i - r₀ = ⟪(M x.1 - r₀ • ContinuousLinearMap.id ℝ (E (m + 1))) v, v⟫ := by
      dsimp only [M]
      rw [clm_sub_apply, clm_add_apply, clm_smul_apply, clm_smul_apply,
        ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, ContinuousLinearMap.id_apply,
        hv_orth, zero_smul, smul_zero, add_zero, inner_sub_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hv_norm, one_pow, mul_one, hri_eq]
    rw [hdiff_inner]
    calc |⟪(M x.1 - r₀ • ContinuousLinearMap.id ℝ (E (m + 1))) v, v⟫|
        ≤ ‖(M x.1 - r₀ • ContinuousLinearMap.id ℝ (E (m + 1))) v‖ * ‖v‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖M x.1 - r₀ • ContinuousLinearMap.id ℝ (E (m + 1))‖ * ‖v‖) * ‖v‖ :=
          mul_le_mul_of_nonneg_right ((M x.1 - r₀ • ContinuousLinearMap.id ℝ (E (m + 1))).le_opNorm v) (norm_nonneg _)
      _ = ‖M x.1 - r₀ • ContinuousLinearMap.id ℝ (E (m + 1))‖ := by rw [hv_norm]; ring
      _ < ε * r₀ := hclose
  have hop_nn' := hpinch_lem hL'_int hL'_sm hK'_sol hr₀ hr_pos hdiag' hpinch_y
  -- Rotate `bcdOp α (-2*α) L' Z' (northPoleVec m)` back to `bcdOp α (-2*α) L Z x.1`!
  have hop_rot : bcdOp α (-2 * α) L'.innerSupportFun (bcdZ m α L'.innerSupportFun) (northPoleVec m) =
      bcdOp α (-2 * α) L.innerSupportFun (bcdZ m α L.innerSupportFun) x.1 := by
    have h1 : bcdOp α (-2 * α) (fun w => L.innerSupportFun (Q w))
        (fun w => bcdZ m α L.innerSupportFun (Q w)) (northPoleVec m) =
        bcdOp α (-2 * α) L.innerSupportFun (bcdZ m α L.innerSupportFun) x.1 := by
      rw [← hQ_np]
      exact bcdOp_comp_orth hL_sm.isC2Plus α (-2 * α) ((contDiffOn_bcdZ hL_sm α).of_le (by simp)) Q hnp_ne
    rw [← h1]
    have hheq : L'.innerSupportFun = fun w => L.innerSupportFun (Q w) := funext hsupp
    have hZev : bcdZ m α L'.innerSupportFun =ᶠ[𝓝 (northPoleVec m)]
        fun w => bcdZ m α L.innerSupportFun (Q w) :=
      Filter.eventually_of_mem (isClosed_singleton.isOpen_compl.mem_nhds hnp_ne) fun w hw => hZ'_eq α w hw
    have hgrad_Z : ∇ (bcdZ m α L'.innerSupportFun) =ᶠ[𝓝 (northPoleVec m)]
        ∇ (fun w => bcdZ m α L.innerSupportFun (Q w)) := by
      filter_upwards [hZev.eventuallyEq_nhds] with w hw
      rw [gradient, gradient, hw.fderiv_eq]
    rw [bcdOp, bcdOp, hgrad_Z.self_of_nhds, hgrad_Z.fderiv_eq, hheq]
  change 0 ≤ bcdOp α (-2 * α) L.innerSupportFun (bcdZ m α L.innerSupportFun) x.1
  rwa [← hop_rot]

/-- **BCD uniqueness for `1 / 2 < α` (`2 ≤ m`, i.e., `n = m + 1 ≥ 3`)**:
every smooth strictly convex `L ∈ 𝒦_o` solving `K_L = h_L^{α⁻¹}` is `unitBall (m + 1)`. -/
theorem bcd_uniqueness_unit_gt_half {m : ℕ} (hm : 2 ≤ m) {α : ℝ} (hα : 1 / 2 < α)
    {L : ConvexBody (E (m + 1))} (hL_int : HasOriginInInterior L)
    (hL_sm : L.IsSmoothStrictlyConvex)
    (hK_eq : ∀ u : Sphere (m + 1), L.gaussCurvature u = (L.innerSupportFun u.1) ^ α⁻¹) :
    L = unitBall (m + 1) := by
  have hα_pos : 0 < α := by linarith
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have : CompactSpace (Sphere (m + 1)) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E (m + 1)) 1)
  have hW_cont : Continuous (fun x : Sphere (m + 1) => bcdW m α L.innerSupportFun x.1) :=
    (continuousOn_bcdW hL_sm.isC2Plus α).comp_continuous continuous_subtypeVal fun x =>
      norm_pos_iff.mp (by rw [mem_sphere_zero_iff_norm.mp x.2]; exact one_pos)
  have hne : (Set.univ : Set (Sphere (m + 1))).Nonempty :=
    ⟨⟨northPoleVec m, by simp [northPoleVec]⟩, mem_univ _⟩
  obtain ⟨x_max, _, hx_max⟩ := isCompact_univ.exists_isMaxOn hne hW_cont.continuousOn
  set M := bcdW m α L.innerSupportFun x_max.1
  let S : Set (Sphere (m + 1)) := {x | bcdW m α L.innerSupportFun x.1 = M}
  have hS_closed : IsClosed S := isClosed_eq hW_cont continuous_const
  have hZ_cd2 : ContDiffOn ℝ 2 (bcdZ m α L.innerSupportFun) ({0}ᶜ : Set (E (m + 1))) :=
    (contDiffOn_bcdZ hL_sm α).of_le (by simp)
  have hZ_hom : ∀ z (t : ℝ), 0 < t →
      bcdZ m α L.innerSupportFun (t • z) = bcdZ m α L.innerSupportFun z := fun z t ht => by
    by_cases hz : z = 0
    · subst hz; simp
    · exact bcdZ_smul_pos hL_sm.isC2Plus α hz ht
  -- Every `x₀ ∈ S` is an umbilic point with `∇_tan h(x₀) = 0`, AND `S` is open via local strong maximum principle!
  have hmax_props : ∀ x₀ ∈ S,
      (∀ v : E (m + 1), ⟪x₀.1, v⟫ = 0 → ⟪∇ L.innerSupportFun x₀.1, v⟫ = 0) ∧
      (∃ (Q : E (m + 1) ≃ₗᵢ[ℝ] E (m + 1)) (r₀ : ℝ),
        Q (northPoleVec m) = x₀.1 ∧ 0 < r₀ ∧
        (∀ i : Fin m, fderiv ℝ (∇ (gnomonicSupportFn L Q)) 0 (EuclideanSpace.single i 1) =
          r₀ • EuclideanSpace.single i 1) ∧
        bcdZ m α L.innerSupportFun x₀.1 = (m : ℝ) * M) := by
    intro x₀ hx₀
    obtain ⟨Q, r, hQ_np, hr_pos, hdiag⟩ := exists_orth_diag_hessian hL_sm.isC2Plus x₀
    obtain ⟨hsupp, hL'_int, hL'_sm, hK'_eq, hZ'_eq, hW'_eq, hgnom⟩ := orthRotate_props hL_int hL_sm Q
    set L' := linearImage (Q.symm : E (m + 1) →ₗ[ℝ] E (m + 1)) L
    have hnp_ne : northPoleVec m ≠ 0 := norm_pos_iff.mp (by rw [norm_northPoleVec]; exact one_pos)
    have hK'_sol : ∀ u : Sphere (m + 1), L'.gaussCurvature u = (L'.innerSupportFun u.1) ^ α⁻¹ := fun u => by
      rw [hK'_eq u, hK_eq _, hsupp u.1]; rfl
    have hdiag' : ∀ i : Fin m,
        fderiv ℝ (∇ (gnomonicSupportFn L' (LinearIsometryEquiv.refl ℝ (E (m + 1))))) 0
          (EuclideanSpace.single i 1) = r i • EuclideanSpace.single i 1 := by
      rw [hgnom]; exact hdiag
    have hmaxW' : ∀ x : Sphere (m + 1), bcdW m α L'.innerSupportFun x.1 ≤ bcdW m α L'.innerSupportFun (northPoleVec m) := by
      intro x
      have hx_ne : x.1 ≠ 0 := norm_pos_iff.mp (by rw [mem_sphere_zero_iff_norm.mp x.2]; exact one_pos)
      rw [hW'_eq α x.1 hx_ne, hW'_eq α (northPoleVec m) hnp_ne, hQ_np]
      have hle := hx_max (mem_univ (sphereHomeomorphOfLinearIsometryEquiv Q x))
      change bcdW m α L.innerSupportFun (Q x.1) ≤ M at hle
      have hx₀_eq : bcdW m α L.innerSupportFun x₀.1 = M := hx₀
      linarith
    obtain ⟨⟨r₀, hr₀, humb⟩, hu1_zero⟩ :=
      umbilic_and_grad_zero_at_isMax_bcdW hm hα hL'_int hL'_sm hK'_sol hr_pos hdiag' hmaxW'
    have hgrad_x₀ : ∀ v : E (m + 1), ⟪x₀.1, v⟫ = 0 → ⟪∇ L.innerSupportFun x₀.1, v⟫ = 0 := by
      intro v hv
      let u := gnomonicSupportFn L' (LinearIsometryEquiv.refl ℝ (E (m + 1)))
      have hu_eq' : u = fun y => L'.innerSupportFun (gnomonicLift y) := funext fun y => by
        dsimp only [u, gnomonicSupportFn]; exact supportFn_eq_innerSupportFun L' _
      have hgrad_u0 : ∇ u 0 = gnomonicProj m (∇ L'.innerSupportFun (northPoleVec m)) := by
        have hd := ((ConvexBody.isC2Plus_iff.mp hL'_sm.isC2Plus).1.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hnp_ne)).differentiableAt (by norm_num)
        have hfd : HasFDerivAt u ((fderiv ℝ L'.innerSupportFun (northPoleVec m)).comp
            (gnomonicEmbed m).toContinuousLinearMap) 0 := by
          rw [hu_eq']
          have hd0 : HasFDerivAt L'.innerSupportFun (fderiv ℝ L'.innerSupportFun (northPoleVec m))
              (gnomonicLift (0 : E m)) := by simpa [gnomonicLift] using hd.hasFDerivAt
          exact hd0.comp (0 : E m) (hasFDerivAt_gnomonicLift 0)
        have hgr : HasGradientAt u (gnomonicProj m (∇ L'.innerSupportFun (northPoleVec m))) 0 := by
          rw [hasGradientAt_iff_hasFDerivAt]
          convert hfd using 1; ext w
          simp only [toDual_apply_apply, ContinuousLinearMap.comp_apply,
            LinearIsometry.coe_toContinuousLinearMap, ← inner_gnomonicEmbed_right]
          rw [hd.hasGradientAt.hasFDerivAt.fderiv]; rfl
        exact hgr.gradient
      have hgrad_u0_zero : ∇ u 0 = 0 := by
        have hu_diff : DifferentiableAt ℝ u 0 := by
          rw [hu_eq']
          exact (((ConvexBody.isC2Plus_iff.mp hL'_sm.isC2Plus).1.comp ((contDiff_gnomonicLift m).of_le (by simp)).contDiffOn
            fun y _ => gnomonicLift_ne_zero y).contDiffAt (isOpen_univ.mem_nhds (mem_univ 0))).differentiableAt (by norm_num)
        ext k
        have h1 := hu1_zero k
        rw [hu_diff.hasGradientAt.hasFDerivAt.fderiv, toDual_apply_apply] at h1
        change ⟪∇ u 0, EuclideanSpace.single k (1 : ℝ)⟫ = 0 at h1
        rw [EuclideanSpace.inner_single_right] at h1
        simpa using h1
      have hQv_last : (Q.symm v) (Fin.last m) = 0 := by
        rw [← hQ_np, ← Q.symm.inner_map_map, Q.symm_apply_apply, northPoleVec,
          EuclideanSpace.inner_single_left] at hv
        simpa using hv
      have hQv_emb : Q.symm v = gnomonicEmbed m (gnomonicProj m (Q.symm v)) := by
        ext j; refine Fin.lastCases ?_ (fun k => ?_) j
        · simp [hQv_last]
        · simp [gnomonicProj, Fin.init]
      have hgrad_rot : ∇ L'.innerSupportFun (northPoleVec m) = Q.symm (∇ L.innerSupportFun x₀.1) := by
        have hx_ne : x₀.1 ≠ 0 := norm_pos_iff.mp (by rw [mem_sphere_zero_iff_norm.mp x₀.2]; exact one_pos)
        have hd := ((ConvexBody.isC2Plus_iff.mp hL_sm.isC2Plus).1.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hx_ne)).differentiableAt (by norm_num)
        have hfd : HasFDerivAt L'.innerSupportFun ((fderiv ℝ L.innerSupportFun x₀.1).comp Q.toContinuousLinearMap) (northPoleVec m) := by
          rw [show L'.innerSupportFun = fun w => L.innerSupportFun (Q w) from funext hsupp]
          have h1 : HasFDerivAt L.innerSupportFun (fderiv ℝ L.innerSupportFun x₀.1) (Q (northPoleVec m)) := by
            rw [hQ_np]; exact hd.hasFDerivAt
          simpa [Function.comp_def] using h1.comp (northPoleVec m) Q.toContinuousLinearMap.hasFDerivAt
        have hgr : HasGradientAt L'.innerSupportFun (Q.symm (∇ L.innerSupportFun x₀.1)) (northPoleVec m) := by
          rw [hasGradientAt_iff_hasFDerivAt]
          convert hfd using 1; ext w
          simp only [toDual_apply_apply, ContinuousLinearMap.comp_apply]
          rw [← Q.inner_map_map, Q.apply_symm_apply, hd.hasGradientAt.hasFDerivAt.fderiv]; rfl
        exact hgr.gradient
      rw [← Q.symm.inner_map_map, ← hgrad_rot, hQv_emb, inner_gnomonicEmbed_right, ← hgrad_u0,
        hgrad_u0_zero, inner_zero_left]
    have hZ_eq_mM : bcdZ m α L.innerSupportFun x₀.1 = (m : ℝ) * M := by
      have hx₀_eq : bcdW m α L.innerSupportFun x₀.1 = M := hx₀
      rw [← hx₀_eq, ← hQ_np, ← hZ'_eq α _ hnp_ne, ← hW'_eq α _ hnp_ne]
      have hnorm := opNorm_hessian_eq_max_diag hL'_sm.isC2Plus hr_pos hdiag'
        (i₁ := ⟨0, by omega⟩) (fun i => by rw [humb i, humb ⟨0, by omega⟩])
      rw [humb ⟨0, by omega⟩] at hnorm
      -- Trace at `northPoleVec m` equals `m * r₀`!
      have htr : LinearMap.trace ℝ (E (m + 1)) (fderiv ℝ (∇ L'.innerSupportFun) (northPoleVec m)).toLinearMap =
          (m : ℝ) * r₀ := by
        let b0 := EuclideanSpace.basisFun (Fin (m + 1)) ℝ
        rw [LinearMap.trace_eq_matrix_trace ℝ b0.toBasis, Matrix.trace, Fin.sum_univ_castSucc]
        have hlast : LinearMap.toMatrix b0.toBasis b0.toBasis
            (fderiv ℝ (∇ L'.innerSupportFun) (northPoleVec m)).toLinearMap (Fin.last m) (Fin.last m) = 0 := by
          change (fderiv ℝ (∇ L'.innerSupportFun) (northPoleVec m) (northPoleVec m)) (Fin.last m) = 0
          rw [ConvexBody.fderiv_gradient_self (ConvexBody.isC2Plus_iff.mp hL'_sm.isC2Plus).1
            (fun z _ ht => L'.innerSupportFun_smul_of_nonneg z ht) hnp_ne]; rfl
        simp only [Matrix.diag_apply]
        rw [hlast, add_zero]
        have heach : ∀ i : Fin m, LinearMap.toMatrix b0.toBasis b0.toBasis
            (fderiv ℝ (∇ L'.innerSupportFun) (northPoleVec m)).toLinearMap i.castSucc i.castSucc = r₀ := fun i => by
          have hbi : gnomonicEmbed m (EuclideanSpace.single i (1 : ℝ)) = b0 i.castSucc := by
            ext j; refine Fin.lastCases ?_ (fun k => ?_) j
            · simp [b0, (Fin.castSucc_ne_last i).symm]
            · simp [b0]
          rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
            EuclideanSpace.basisFun_repr]
          change (fderiv ℝ (∇ L'.innerSupportFun) (northPoleVec m) (b0 i.castSucc)) i.castSucc = r₀
          have hc : (fderiv ℝ (∇ L'.innerSupportFun) (northPoleVec m) (b0 i.castSucc)) i.castSucc =
              ⟪fderiv ℝ (∇ L'.innerSupportFun) (northPoleVec m) (b0 i.castSucc), b0 i.castSucc⟫ := by
            have hb : b0 i.castSucc = EuclideanSpace.single i.castSucc (1 : ℝ) := by simp [b0]
            rw [show ⟪fderiv ℝ (∇ L'.innerSupportFun) (northPoleVec m) (b0 i.castSucc), b0 i.castSucc⟫ =
                ⟪fderiv ℝ (∇ L'.innerSupportFun) (northPoleVec m) (b0 i.castSucc),
                  EuclideanSpace.single i.castSucc (1 : ℝ)⟫ by rw [hb],
              EuclideanSpace.inner_single_right]
            simp
          rw [hc, ← hbi]
          let u := gnomonicSupportFn L' (LinearIsometryEquiv.refl ℝ (E (m + 1)))
          have hu_eq : u = fun y => L'.innerSupportFun (gnomonicLift y) := funext fun y => by
            dsimp only [u, gnomonicSupportFn]; exact supportFn_eq_innerSupportFun L' _
          have hgrad_u : ∀ y : E m, ∇ u y = gnomonicProj m (∇ L'.innerSupportFun (gnomonicLift y)) := fun y => by
            have hd := ((ConvexBody.isC2Plus_iff.mp hL'_sm.isC2Plus).1.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds
              (gnomonicLift_ne_zero y))).differentiableAt (by norm_num)
            have hfd : HasFDerivAt u ((fderiv ℝ L'.innerSupportFun (gnomonicLift y)).comp
                (gnomonicEmbed m).toContinuousLinearMap) y := by
              rw [hu_eq]; exact hd.hasFDerivAt.comp y (hasFDerivAt_gnomonicLift y)
            have hgr : HasGradientAt u (gnomonicProj m (∇ L'.innerSupportFun (gnomonicLift y))) y := by
              rw [hasGradientAt_iff_hasFDerivAt]
              convert hfd using 1; ext v
              simp only [toDual_apply_apply, ContinuousLinearMap.comp_apply,
                LinearIsometry.coe_toContinuousLinearMap, ← inner_gnomonicEmbed_right]
              rw [hd.hasGradientAt.hasFDerivAt.fderiv]; rfl
            exact hgr.gradient
          have hgd : DifferentiableAt ℝ (∇ L'.innerSupportFun) (northPoleVec m) := by
            have h1 : ContDiffOn ℝ 1 (∇ L'.innerSupportFun) ({0}ᶜ : Set (E (m + 1))) :=
              (toDual ℝ (E (m + 1))).symm.contDiff.comp_contDiffOn
                ((ConvexBody.isC2Plus_iff.mp hL'_sm.isC2Plus).1.fderiv_of_isOpen isClosed_singleton.isOpen_compl le_rfl)
            exact (h1.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hnp_ne)).differentiableAt one_ne_zero
          have hhess_u : fderiv ℝ (∇ u) 0 =
              (gnomonicProj m).toContinuousLinearMap.comp
                ((fderiv ℝ (∇ L'.innerSupportFun) (northPoleVec m)).comp (gnomonicEmbed m).toContinuousLinearMap) := by
            rw [show ∇ u = fun y => gnomonicProj m (∇ L'.innerSupportFun (gnomonicLift y)) from funext hgrad_u]
            have hgr0 : HasFDerivAt (∇ L'.innerSupportFun) (fderiv ℝ (∇ L'.innerSupportFun) (northPoleVec m))
                (gnomonicLift (0 : E m)) := by simpa [gnomonicLift] using hgd.hasFDerivAt
            exact ((gnomonicProj m).toContinuousLinearMap.hasFDerivAt.comp 0
              (hgr0.comp 0 (hasFDerivAt_gnomonicLift 0))).fderiv
          have h2 : ⟪fderiv ℝ (∇ L'.innerSupportFun) (northPoleVec m) (gnomonicEmbed m (EuclideanSpace.single i 1)),
              gnomonicEmbed m (EuclideanSpace.single i 1)⟫ = ⟪fderiv ℝ (∇ u) 0 (EuclideanSpace.single i 1),
              EuclideanSpace.single i 1⟫ := by
            rw [hhess_u]
            simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
              LinearIsometry.coe_toContinuousLinearMap, ← inner_gnomonicEmbed_right]
          rw [h2, hdiag' i, humb i, real_inner_smul_left, real_inner_self_eq_norm_sq]; simp
        simp_rw [heach]; simp
      rw [bcdZ, bcdW, htr, hnorm]
      field_simp [hm_pos.ne']
    refine ⟨hgrad_x₀, Q, r₀, hQ_np, hr₀, fun i => by rw [hdiag i, humb i], hZ_eq_mM⟩
  -- Openness of `S` via local strong maximum principle on `ball 0 δ`!
  have hS_open : IsOpen S := by
    rw [Metric.isOpen_iff]
    intro x₀ hx₀
    obtain ⟨_, Q, r₀, hQ_np, hr₀, humb, hZ_x₀⟩ := hmax_props x₀ hx₀
    obtain ⟨δ, hδ, hOp_ball⟩ := bcdOp_neg_two_nonneg_near_umbilic hm hα hL_int hL_sm hK_eq Q hr₀ humb
    have hmax_Z : IsMaxOn (fun y : E m => bcdZ m α L.innerSupportFun (Q (gnomonicLift y)))
        (Metric.ball (0 : E m) δ) 0 := by
      intro y _
      have h1 : bcdZ m α L.innerSupportFun (Q (gnomonicLift y)) =
          bcdZ m α L.innerSupportFun (Q (gnomonicSphere y).1) := by
        have hlift : Q (gnomonicLift y) = ‖gnomonicLift y‖ • Q (gnomonicSphere y).1 := by
          rw [← map_smul]; congr 1
          change gnomonicLift y = ‖gnomonicLift y‖ • (‖gnomonicLift y‖⁻¹ • gnomonicLift y)
          rw [smul_smul, mul_inv_cancel₀ (norm_gnomonicLift_pos y).ne', one_smul]
        rw [hlift]; exact hZ_hom _ _ (norm_gnomonicLift_pos y)
      have h0 : bcdZ m α L.innerSupportFun (Q (gnomonicLift 0)) = (m : ℝ) * M := by
        rw [gnomonicLift, map_zero, zero_add, hQ_np]; exact hZ_x₀
      change bcdZ m α L.innerSupportFun (Q (gnomonicLift y)) ≤
        bcdZ m α L.innerSupportFun (Q (gnomonicLift 0))
      rw [h1, h0]
      let xy : Sphere (m + 1) := sphereHomeomorphOfLinearIsometryEquiv Q (gnomonicSphere y)
      calc bcdZ m α L.innerSupportFun xy.1 ≤ (m : ℝ) * bcdW m α L.innerSupportFun xy.1 :=
            bcdZ_le_mul_bcdW (by omega) hL_int hL_sm α xy
        _ ≤ (m : ℝ) * M := mul_le_mul_of_nonneg_left (hx_max (mem_univ xy)) hm_pos.le
    have hconst_ball := eqOn_const_of_bcdOp_nonneg_of_isMaxOn_ball hL_int hL_sm.isC2Plus hα_pos hδ
      hZ_cd2 hZ_hom Q hOp_ball hmax_Z
    -- Pick `η = min (1 / 4) (δ / 2) > 0`: for `dist w x₀ < η`, `y = gnomonicSphereInv (Q⁻¹ w) ∈ ball 0 δ`!
    refine ⟨min (1 / 4) (δ / 2), lt_min (by norm_num) (half_pos hδ), fun w hw => ?_⟩
    set w' : Sphere (m + 1) := sphereHomeomorphOfLinearIsometryEquiv Q.symm w
    have hdist : ‖w'.1 - northPoleVec m‖ < min (1 / 4) (δ / 2) := by
      have h1 : dist w x₀ < min (1 / 4) (δ / 2) := Metric.mem_ball.mp hw
      change ‖w.1 - x₀.1‖ < _ at h1
      have h2 : w'.1 - northPoleVec m = Q.symm (w.1 - x₀.1) := by
        rw [map_sub, show Q.symm x₀.1 = northPoleVec m from by rw [← hQ_np, Q.symm_apply_apply]]; rfl
      rw [h2, Q.symm.norm_map]; exact h1
    have hlast_ge : (3 / 4 : ℝ) < w'.1 (Fin.last m) := by
      have h1 := PiLp.norm_apply_le (w'.1 - northPoleVec m) (Fin.last m)
      have h2 : |w'.1 (Fin.last m) - 1| < 1 / 4 := by
        have hlt := h1.trans_lt (hdist.trans_le (min_le_left _ _))
        simpa [Real.norm_eq_abs, northPoleVec] using hlt
      linarith [(abs_lt.mp h2).1]
    have hw'_up : w' ∈ upperHemisphere m := by change 0 < w'.1 (Fin.last m); linarith
    set y := gnomonicSphereInv w'
    have hy_ball : y ∈ Metric.ball (0 : E m) δ := by
      dsimp only [y, gnomonicSphereInv]
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith))]
      have hproj_lt : ‖gnomonicProj m w'.1‖ < δ / 2 := by
        have heq : gnomonicProj m w'.1 = gnomonicProj m (w'.1 - northPoleVec m) := by
          ext j; simp [gnomonicProj, Fin.init, northPoleVec]
        rw [heq]
        have hle : ‖gnomonicProj m (w'.1 - northPoleVec m)‖ ≤ ‖w'.1 - northPoleVec m‖ := by
          rw [← (gnomonicEmbed m).norm_map]
          have hsq : ‖gnomonicEmbed m (gnomonicProj m (w'.1 - northPoleVec m))‖ ^ 2 ≤
              ‖w'.1 - northPoleVec m‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
            have hs : ∑ i : Fin m, ‖gnomonicEmbed m (gnomonicProj m (w'.1 - northPoleVec m)) i.castSucc‖ ^ 2 =
                ∑ i : Fin m, ‖(w'.1 - northPoleVec m) i.castSucc‖ ^ 2 :=
              Finset.sum_congr rfl fun i _ => by simp [gnomonicProj, Fin.init]
            rw [hs, gnomonicEmbed_apply_last, norm_zero, zero_pow two_ne_zero, add_zero]
            exact le_add_of_nonneg_right (sq_nonneg _)
          nlinarith [norm_nonneg (gnomonicEmbed m (gnomonicProj m (w'.1 - northPoleVec m))),
            norm_nonneg (w'.1 - northPoleVec m)]
        exact hle.trans_lt (hdist.trans_le (min_le_right _ _))
      have hinv_lt : (w'.1 (Fin.last m))⁻¹ < 4 / 3 := by
        rw [inv_lt_iff_one_lt_mul₀ (by linarith)]; linarith
      nlinarith [norm_nonneg (gnomonicProj m w'.1)]
    have hw_eq : Q (gnomonicSphere y).1 = w.1 := by
      rw [gnomonicSphere_gnomonicSphereInv hw'_up]; exact Q.apply_symm_apply w.1
    have hZ_w : bcdZ m α L.innerSupportFun w.1 = (m : ℝ) * M := by
      have h1 := hconst_ball hy_ball
      change bcdZ m α L.innerSupportFun (Q (gnomonicLift y)) =
        bcdZ m α L.innerSupportFun (Q (gnomonicLift 0)) at h1
      have h2 : bcdZ m α L.innerSupportFun (Q (gnomonicLift y)) = bcdZ m α L.innerSupportFun w.1 := by
        have hlift : Q (gnomonicLift y) = ‖gnomonicLift y‖ • w.1 := by
          rw [← hw_eq, ← map_smul]; congr 1
          change gnomonicLift y = ‖gnomonicLift y‖ • (‖gnomonicLift y‖⁻¹ • gnomonicLift y)
          rw [smul_smul, mul_inv_cancel₀ (norm_gnomonicLift_pos y).ne', one_smul]
        rw [hlift]; exact hZ_hom _ _ (norm_gnomonicLift_pos y)
      have h3 : bcdZ m α L.innerSupportFun (Q (gnomonicLift 0)) = (m : ℝ) * M := by
        rw [gnomonicLift, map_zero, zero_add, hQ_np]; exact hZ_x₀
      linarith
    have hle1 : (m : ℝ) * M ≤ (m : ℝ) * bcdW m α L.innerSupportFun w.1 := by
      rw [← hZ_w]; exact bcdZ_le_mul_bcdW (by omega) hL_int hL_sm α w
    have hle2 : bcdW m α L.innerSupportFun w.1 ≤ M := hx_max (mem_univ w)
    change bcdW m α L.innerSupportFun w.1 = M
    nlinarith
  -- Connectedness of `𝕊^m` (`2 ≤ m`) implies `S = univ`, hence `∇_tan h = 0` everywhere!
  have hconn : IsConnected (Metric.sphere (0 : E (m + 1)) 1) :=
    isConnected_sphere (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      exact_mod_cast (by omega : 1 < m + 1)) (0 : E (m + 1)) zero_le_one
  have : ConnectedSpace (Sphere (m + 1)) := Subtype.connectedSpace hconn
  have hS_univ : S = Set.univ := IsClopen.eq_univ ⟨hS_closed, hS_open⟩ ⟨x_max, rfl⟩
  have hgrad0 : ∀ (x : Sphere (m + 1)) (v : E (m + 1)),
      ⟪x.1, v⟫ = 0 → ⟪∇ L.innerSupportFun x.1, v⟫ = 0 := fun x =>
    (hmax_props x (hS_univ ▸ mem_univ x)).1
  obtain ⟨r₀, hr₀, hL_ball⟩ :=
    eq_smul_unitBall_of_tangential_grad_zero (by omega : 1 ≤ m) hL_int (ConvexBody.isC2Plus_iff.mp hL_sm.isC2Plus).1 hgrad0
  exact eq_unitBall_of_eq_smul_unitBall hα_pos hK_eq hr₀ hL_ball

end HighAlpha

end UnifiedFlow.Rigidity.BCD
