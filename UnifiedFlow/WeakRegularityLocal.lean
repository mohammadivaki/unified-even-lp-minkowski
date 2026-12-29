/-
Adapted from M. N. Ivaki's Lean formalization of Iterations of curvature images,
PDE/GnomonicC11.
https://github.com/mohammadivaki/curvature-image-iterations/blob/227beb432bfb0c299e064e6afa2874f45d234097/CurvatureImageIterations/PDE/GnomonicC11.lean
-/
module

public import UnifiedFlow.WeakRegularityChart
public import CurvatureImageIterations.PDE.GnomonicC11

/-! # Local Lipschitz continuity of the gradient -/

@[expose] public section
noncomputable section

open scoped RealInnerProductSpace Pointwise Topology ENNReal NNReal ContDiff Gradient Matrix
  Classical
open Set Metric Filter MeasureTheory InnerProductSpace CurvatureImageIterations

namespace UnifiedFlow.WeakRegularity

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000

private lemma convexOn_const_mul {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {s : Set E} {f : E → ℝ} {c : ℝ} (hc : 0 ≤ c) (hf : ConvexOn ℝ s f) :
    ConvexOn ℝ s (fun x => c * f x) :=
  ⟨hf.1, fun x hx y hy a b ha hb hab => by
    have h := mul_le_mul_of_nonneg_left (hf.2 hx hy ha hb hab) hc
    simp only [smul_eq_mul] at h ⊢; linarith⟩

private lemma convexOn_comp_affineEquiv {d : ℕ}
    {u : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (T : EuclideanSpace ℝ (Fin (d + 1)) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin (d + 1)))
    (hu : ConvexOn ℝ Set.univ u) :
    ConvexOn ℝ Set.univ (fun z => u (T z)) :=
  ⟨convex_univ, fun x _ y _ a b ha hb hab => by
    have hlin : ∀ w, T w = T 0 + (T.linear : _ →ₗ[ℝ] _) w := fun w => by
      have h := T.toAffineMap.linear_apply_vsub w 0
      simp only [vsub_eq_sub, sub_zero] at h
      change (T.linear : _ →ₗ[ℝ] _) w = T w - T 0 at h
      rw [h]; abel
    have hT : T (a • x + b • y) = a • T x + b • T y := by
      rw [hlin, hlin x, hlin y, map_add, map_smul, map_smul]
      calc T 0 + (a • T.linear x + b • T.linear y)
          = (a + b) • T 0 + (a • T.linear x + b • T.linear y) := by rw [hab, one_smul]
        _ = a • (T 0 + T.linear x) + b • (T 0 + T.linear y) := by module
    dsimp only; rw [hT]; exact hu.2 (mem_univ _) (mem_univ _) ha hb hab⟩

private lemma local_lipschitz_grad_of_quad_upper {d : ℕ}
    {u : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} {r C : ℝ}
    (hr : 0 < r) (hC : 0 < C)
    (hu_conv : ConvexOn ℝ Set.univ u) (hu_cd : ContDiff ℝ 1 u)
    (hquad : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) r,
      ∀ h ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) r,
        u (x + h) - u x - ⟪∇ u x, h⟫ ≤ C * ‖h‖ ^ 2) :
    ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) (r / 4),
      ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) (r / 4),
        ‖∇ u y - ∇ u x‖ ≤ (4 * C) * ‖y - x‖ := by
  intro x hx y hy
  by_cases hxy : y = x
  · subst hxy; simp
  by_cases hgx : ∇ u y - ∇ u x = 0
  · rw [hgx, norm_zero]; positivity
  have hx_r : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) r :=
    Metric.ball_subset_ball (by linarith) hx
  have hgn : 0 < ‖∇ u y - ∇ u x‖ := norm_pos_iff.mpr hgx
  have hxy_n : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hxy_lt : ‖y - x‖ < r / 2 := by
    have h1 := mem_ball_zero_iff.mp hx; have h2 := mem_ball_zero_iff.mp hy
    exact (norm_sub_le y x).trans_lt (by linarith)
  set z : EuclideanSpace ℝ (Fin (d + 1)) := (‖y - x‖ / ‖∇ u y - ∇ u x‖) • (∇ u y - ∇ u x)
  have hz_norm : ‖z‖ = ‖y - x‖ := by
    dsimp only [z]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hgn.ne']
  have hyxz_norm : ‖y - x + z‖ ≤ 2 * ‖y - x‖ := by
    calc ‖y - x + z‖ ≤ ‖y - x‖ + ‖z‖ := norm_add_le _ _
      _ = 2 * ‖y - x‖ := by rw [hz_norm]; ring
  have hyxz_in : y - x + z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) r := by
    rw [mem_closedBall_zero_iff]; linarith
  have hconv_y := PaperLib.MongeAmpere.inner_grad_le_sub_of_convex hu_conv
    (hu_cd.differentiable one_ne_zero y) (y := y + z)
  rw [add_sub_cancel_left] at hconv_y
  have hconv_x := PaperLib.MongeAmpere.inner_grad_le_sub_of_convex hu_conv
    (hu_cd.differentiable one_ne_zero x) (y := y)
  have hq := hquad x hx_r (y - x + z) hyxz_in
  rw [show x + (y - x + z) = y + z by abel, inner_add_right] at hq
  have hinner_le : ⟪∇ u y - ∇ u x, z⟫ ≤ C * ‖y - x + z‖ ^ 2 := by
    rw [inner_sub_left]; linarith
  have hinner_eq : ⟪∇ u y - ∇ u x, z⟫ = ‖y - x‖ * ‖∇ u y - ∇ u x‖ := by
    dsimp only [z]
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]; field_simp [hgn.ne']
  have hsq_le : ‖y - x + z‖ ^ 2 ≤ 4 * ‖y - x‖ ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) hyxz_norm 2
    linarith [show (2 * ‖y - x‖) ^ 2 = 4 * ‖y - x‖ ^ 2 by ring]
  have hmul : ‖y - x‖ * ‖∇ u y - ∇ u x‖ ≤ ‖y - x‖ * ((4 * C) * ‖y - x‖) := by
    have : C * ‖y - x + z‖ ^ 2 ≤ C * (4 * ‖y - x‖ ^ 2) := mul_le_mul_of_nonneg_left hsq_le hC.le
    linarith
  exact le_of_mul_le_mul_left hmul hxy_n

theorem local_gnomonic {m : ℕ} (hm : 1 ≤ m)
    {L : ConvexBody (E (m + 1))} (hL : HasOriginInInterior L)
    {f_L : PosContSphere (m + 1)} {p : ℝ} {w : E (m + 1) → ℝ}
    (hw : ∀ v : Sphere (m + 1), 0 < w v.1)
    (hs : ∀ v : Sphere (m + 1), ContDiffAt ℝ ∞ w v.1)
    (hfL : (mixedVolumeContext (by omega : 2 ≤ m + 1)).HasCurvatureFn L f_L)
    (hsol : ∀ u : Sphere (m + 1), f_L u = w u.1 * (supportOnSphere L u) ^ (p - 1))
    (Q : E (m + 1) ≃ₗᵢ[ℝ] E (m + 1)) :
    ∃ r_loc > 0, ∃ L_loc > 0,
      ∀ x ∈ Metric.ball (0 : E m) r_loc, ∀ y ∈ Metric.ball (0 : E m) r_loc,
        ‖∇ (gnomonicSupportFn L Q) y - ∇ (gnomonicSupportFn L Q) x‖ ≤ L_loc * ‖y - x‖ := by
  obtain ⟨d, rfl⟩ : ∃ d, m = d + 1 := ⟨m - 1, by omega⟩
  let Ed := EuclideanSpace ℝ (Fin (d + 1))
  let u : Ed → ℝ := gnomonicSupportFn L Q
  have hu_conv : ConvexOn ℝ Set.univ u := convexOn_gnomonicSupportFn L Q
  have hu_cd : ContDiff ℝ 1 u := contDiff_one_gnomonicSupportFn hm hL hfL Q
  have hu_pos : ∀ y : Ed, 0 < u y := gnomonicSupportFn_pos_of_hasOriginInInterior hL Q
  let g : Ed → ℝ := fun y =>
    factor w Q y * (1 + ‖y‖ ^ 2) ^ (-(((d + 1 : ℕ) + 1 + p : ℝ) / 2)) * (u y) ^ (p - 1)
  have hMA_u : TauCeti.mongeAmpereMeasure (volume : Measure Ed) (fun y => (u y : EReal)) =
      (volume : Measure Ed).withDensity (fun y => ENNReal.ofReal (g y)) := by
    simpa [u, g] using mongeAmpere_weighted hm hL hfL hsol Q
  have hg_pos : ∀ y : Ed, 0 < g y := fun y =>
    mul_pos (mul_pos (factor_pos hw Q y) (Real.rpow_pos_of_pos (by positivity) _))
      (Real.rpow_pos_of_pos (hu_pos y) _)
  have hg_cd : ContDiff ℝ 1 g := by
    have h1 : ContDiff ℝ 1 (fun y : Ed => (1 + ‖y‖ ^ 2) ^ (-(((d + 1 : ℕ) + 1 + p : ℝ) / 2))) :=
      ContDiff.rpow_const_of_ne (contDiff_const.add ((contDiff_norm_sq ℝ).of_le le_top))
        (fun y => (by positivity : (0 : ℝ) < 1 + ‖y‖ ^ 2).ne')
    have h2 : ContDiff ℝ 1 (fun y : Ed => (u y) ^ (p - 1)) :=
      ContDiff.rpow_const_of_ne hu_cd (fun y => (hu_pos y).ne')
    exact (((factor_smooth hs Q).of_le (by simp)).mul h1).mul h2
  -- Bounds and Lipschitz constant for `g` on `closedBall 0 2`.
  have hK2_comp : IsCompact (Metric.closedBall (0 : Ed) 2) := isCompact_closedBall 0 2
  obtain ⟨y_min, hy_min, hg_min⟩ :=
    hK2_comp.exists_isMinOn ⟨0, mem_closedBall_self (by norm_num)⟩ hg_cd.continuous.continuousOn
  obtain ⟨y_max, hy_max, hg_max⟩ :=
    hK2_comp.exists_isMaxOn ⟨0, mem_closedBall_self (by norm_num)⟩ hg_cd.continuous.continuousOn
  set g_lo : ℝ := g y_min
  set g_hi : ℝ := g y_max
  have hg_lo_pos : 0 < g_lo := hg_pos y_min
  have hg_hi_pos : 0 < g_hi := hg_pos y_max
  obtain ⟨M_dg, hM_dg⟩ := hK2_comp.exists_bound_of_continuousOn
    (hg_cd.continuous_fderiv one_ne_zero).continuousOn
  set L_g : ℝ := max 0 M_dg
  have hg_lip2 : ∀ a ∈ Metric.closedBall (0 : Ed) 2, ∀ b ∈ Metric.closedBall (0 : Ed) 2,
      |g a - g b| ≤ L_g * ‖a - b‖ := by
    have hlip : LipschitzOnWith L_g.toNNReal g (Metric.closedBall (0 : Ed) 2) :=
      (convex_closedBall (0 : Ed) 2).lipschitzOnWith_of_nnNorm_fderiv_le (𝕜 := ℝ)
        (fun y _ => hg_cd.differentiable one_ne_zero y)
        (fun y hy => by
          rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (le_max_left _ _)]
          exact (hM_dg y hy).trans (le_max_right _ _))
    intro a ha b hb
    have h := hlip.dist_le_mul a ha b hb
    rwa [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (le_max_left _ _)] at h
  set K_g : ℝ := L_g / g_lo
  have hKg_nn : 0 ≤ K_g := div_nonneg (le_max_left _ _) hg_lo_pos.le
  obtain ⟨δ_s, hδs_pos, hδs_le, hStep0⟩ := exists_quad_upper_of_small_section d hKg_nn
  -- Uniform strict convexity height `h₀ > 0` on `closedBall 0 (1/2) × sphere 0 δ_s`.
  have hgrad_cont : Continuous (∇ u) :=
    (toDual ℝ Ed).symm.continuous.comp (hu_cd.continuous_fderiv one_ne_zero)
  let D_gap : Ed × Ed → ℝ := fun q => u (q.1 + q.2) - u q.1 - ⟪∇ u q.1, q.2⟫
  have hD_cont : Continuous D_gap :=
    ((hu_cd.continuous.comp (continuous_fst.add continuous_snd)).sub
      (hu_cd.continuous.comp continuous_fst)).sub
      ((hgrad_cont.comp continuous_fst).inner continuous_snd)
  let K_prod : Set (Ed × Ed) := Metric.closedBall (0 : Ed) (1 / 2) ×ˢ Metric.sphere (0 : Ed) δ_s
  have hK_prod_comp : IsCompact K_prod :=
    (isCompact_closedBall 0 (1 / 2)).prod (isCompact_sphere 0 δ_s)
  have hK_prod_ne : K_prod.Nonempty := by
    refine ⟨(0, δ_s • EuclideanSpace.single ⟨0, Nat.succ_pos d⟩ (1 : ℝ)),
      mem_closedBall_self (by norm_num), ?_⟩
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg hδs_pos.le,
      PiLp.norm_single, norm_one, mul_one]
  obtain ⟨q₀, hq₀K, hq₀_min⟩ := hK_prod_comp.exists_isMinOn hK_prod_ne hD_cont.continuousOn
  have hq₀_ne : q₀.1 ≠ q₀.1 + q₀.2 := fun heq => by
    have h0 : q₀.2 = 0 := by
      have : q₀.1 + 0 = q₀.1 + q₀.2 := by simpa using heq
      exact (add_left_cancel this).symm
    have h1 := mem_sphere_zero_iff_norm.mp hq₀K.2
    rw [h0, norm_zero] at h1; linarith
  have hD_pos : 0 < D_gap q₀ := by
    have hst := strict_support_ineq_gnomonicSupportFn hm hL hfL Q hq₀_ne
    rw [add_sub_cancel_left] at hst; dsimp only [D_gap, u]; linarith
  set h₀ : ℝ := D_gap q₀ / 2
  have hh₀_pos : 0 < h₀ := half_pos hD_pos
  -- Uniform lower section radius `r_low > 0` from global Lipschitz of `u` and bounded `∇ u`.
  obtain ⟨R_lip, hR_lip⟩ := lipschitz_gnomonicSupportFn L Q
  obtain ⟨M_gr, hM_gr⟩ := (isCompact_closedBall (0 : Ed) (1 / 2)).exists_bound_of_continuousOn
    hgrad_cont.continuousOn
  set M_tot : ℝ := (R_lip : ℝ) + max 0 M_gr + 1
  have hM_tot_pos : 0 < M_tot := by
    have : 0 ≤ (R_lip : ℝ) := NNReal.coe_nonneg _
    have : 0 ≤ max 0 M_gr := le_max_left _ _
    dsimp only [M_tot]; linarith
  set r_low : ℝ := min (δ_s / 2) (h₀ / M_tot)
  have hr_low_pos : 0 < r_low := lt_min (half_pos hδs_pos) (div_pos hh₀_pos hM_tot_pos)
  obtain ⟨r_unif, C_unif, hr_unif_pos, hC_unif_pos, hQuad⟩ := hStep0 hr_low_pos
  -- Apply the section estimate at every point of the smaller ball.
  set r_eff : ℝ := min (1 / 2) r_unif
  have hr_eff_pos : 0 < r_eff := lt_min (by norm_num) hr_unif_pos
  set C_eff : ℝ := g_hi ^ (((d + 1 : ℕ) : ℝ)⁻¹) * C_unif
  have hC_eff_pos : 0 < C_eff := mul_pos (Real.rpow_pos_of_pos hg_hi_pos _) hC_unif_pos
  have hquad_all : ∀ x ∈ Metric.ball (0 : Ed) r_eff, ∀ h ∈ Metric.closedBall (0 : Ed) r_eff,
      u (x + h) - u x - ⟪∇ u x, h⟫ ≤ C_eff * ‖h‖ ^ 2 := by
    intro x hx h hh
    have hx_half : x ∈ Metric.closedBall (0 : Ed) (1 / 2) :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (min_le_left _ _) hx)
    have hx2 : x ∈ Metric.closedBall (0 : Ed) 2 :=
      Metric.closedBall_subset_closedBall (by norm_num) hx_half
    set c_x : ℝ := (g x) ^ (-(((d + 1 : ℕ) : ℝ)⁻¹))
    have hgx_pos : 0 < g x := hg_pos x
    have hcx_pos : 0 < c_x := Real.rpow_pos_of_pos hgx_pos _
    have hcx_pow : c_x ^ (d + 1) = (g x)⁻¹ := by
      dsimp only [c_x]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hgx_pos.le, neg_mul,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)), Real.rpow_neg_one]
    let ux : Ed → ℝ := fun y => c_x * (u (x + y) - u x - ⟪∇ u x, y⟫)
    let gx : Ed → ℝ := fun y => g (x + y) / g x
    set h₀x : ℝ := c_x * h₀
    have hux_conv : ConvexOn ℝ Set.univ ux := by
      have h1 : ConvexOn ℝ Set.univ (fun y : Ed => u (x + y)) := by
        have hcomp := convexOn_comp_affineEquiv (AffineEquiv.constVAdd ℝ Ed x) hu_conv
        exact hcomp
      have h2 : ConvexOn ℝ Set.univ (fun y : Ed => u (x + y) + (-u x - ⟪∇ u x, y⟫)) := by
        refine h1.add ⟨convex_univ, fun a _ b _ s t _ _ hst => ?_⟩
        simp only [smul_eq_mul, inner_add_right, real_inner_smul_right]
        have hlin : s * (-u x - ⟪∇ u x, a⟫) + t * (-u x - ⟪∇ u x, b⟫) =
            -(s + t) * u x - (s * ⟪∇ u x, a⟫ + t * ⟪∇ u x, b⟫) := by ring
        rw [hlin, hst]; linarith
      have heq : ux = fun y => c_x * (u (x + y) + (-u x - ⟪∇ u x, y⟫)) :=
        funext fun y => by dsimp only [ux]; ring
      rw [heq]
      exact convexOn_const_mul hcx_pos.le h2
    have hux_cd : ContDiff ℝ 1 ux :=
      contDiff_const.mul (((hu_cd.comp (contDiff_const.add contDiff_id)).sub contDiff_const).sub
        (innerSL ℝ (∇ u x)).contDiff)
    have hux0 : ux 0 = 0 := by simp [ux]
    have hux_grad0 : ∇ ux 0 = 0 := by
      have hmin : IsLocalMin ux 0 := Filter.Eventually.of_forall fun y => by
        rw [hux0]; dsimp only [ux]
        have h1 := PaperLib.MongeAmpere.inner_grad_le_sub_of_convex hu_conv
          (hu_cd.differentiable one_ne_zero x) (y := x + y)
        rw [add_sub_cancel_left] at h1
        exact mul_nonneg hcx_pos.le (by linarith)
      simp [gradient, hmin.fderiv_eq_zero]
    have hMA_ux : TauCeti.mongeAmpereMeasure (volume : Measure Ed) (fun y => (ux y : EReal)) =
        (volume : Measure Ed).withDensity (fun y => ENNReal.ofReal (gx y)) := by
      ext s hs
      let Tx : Ed ≃ᵃ[ℝ] Ed := AffineEquiv.constVAdd ℝ Ed x
      have hux_er : (fun y : Ed => (ux y : EReal)) =
          fun y => (c_x : EReal) * (((fun w => (u w : EReal)) ∘ Tx) y +
            ((inner ℝ y (-(∇ u x)) + (-u x) : ℝ) : EReal)) := funext fun y => by
        simp only [Function.comp_apply, Tx, AffineEquiv.constVAdd_apply, vadd_eq_add,
          ← EReal.coe_add, ← EReal.coe_mul]
        congr 1
        dsimp only [ux]
        rw [inner_neg_right, real_inner_comm]; ring
      rw [hux_er, TauCeti.mongeAmpereMeasure_mul_of_pos volume _ hcx_pos, smul_apply, smul_eq_mul,
        TauCeti.mongeAmpereMeasure_add_affine volume _ (-(∇ u x)) (-u x),
        TauCeti.mongeAmpereMeasure_comp_affineEquiv_apply volume _ Tx hs,
        finrank_euclideanSpace_fin, hcx_pow, hMA_u]
      have hTx_det : |LinearMap.det (Tx.linear : Ed →ₗ[ℝ] Ed)| = 1 := by
        have : (Tx.linear : Ed →ₗ[ℝ] Ed) = LinearMap.id := by ext v; simp [Tx]
        rw [this, LinearMap.det_id, abs_one]
      have hTs_meas : MeasurableSet (Tx '' s) := by
        rw [show Tx '' s = Tx.symm ⁻¹' s from Tx.toEquiv.image_eq_preimage_symm s]
        exact hs.preimage Tx.symm.continuous_of_finiteDimensional.measurable
      rw [hTx_det, ENNReal.ofReal_one, one_mul, withDensity_apply _ hTs_meas, withDensity_apply _ hs]
      have hmeas_emb : MeasurableEmbedding (Tx : Ed → Ed) :=
        (AffineEquiv.toContinuousAffineEquiv Tx).toHomeomorph.measurableEmbedding
      have hmap_vol : Measure.map Tx (volume : Measure Ed) = (volume : Measure Ed) := by
        ext t ht
        rw [Measure.map_apply hmeas_emb.measurable ht,
          show Tx ⁻¹' t = Tx.symm '' t from (Tx.symm.toEquiv.image_eq_preimage_symm t).symm,
          Measure.addHaar_image_affineEquiv volume Tx.symm t]
        have : (Tx.symm.linear : Ed →ₗ[ℝ] Ed) = LinearMap.id := by ext v; simp [Tx]
        rw [this, LinearMap.det_id, abs_one, ENNReal.ofReal_one, one_mul]
      have hchange : ∫⁻ y in Tx '' s, ENNReal.ofReal (g y) ∂volume =
          ∫⁻ y in s, ENNReal.ofReal (g (x + y)) ∂volume := by
        conv_lhs => rw [← hmap_vol]
        rw [← lintegral_indicator hTs_meas, hmeas_emb.lintegral_map, ← lintegral_indicator hs]
        refine lintegral_congr fun y => ?_
        by_cases hy : y ∈ s
        · rw [Set.indicator_of_mem (mem_image_of_mem Tx hy), Set.indicator_of_mem hy]; rfl
        · rw [Set.indicator_of_notMem (fun hm => hy ((Tx.injective.mem_set_image).mp hm)),
            Set.indicator_of_notMem hy]
      rw [hchange, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun hs fun y _ => ?_
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hgx_pos.le)]
      congr 1; dsimp only [gx]; ring
    have hgx_lip : ∀ y ∈ Metric.ball (0 : Ed) 1, |gx y - 1| ≤ K_g * ‖y‖ := fun y hy => by
      have hxy2 : x + y ∈ Metric.closedBall (0 : Ed) 2 := by
        rw [mem_closedBall_zero_iff]
        have h1 := mem_closedBall_zero_iff.mp hx_half
        have h2 := mem_ball_zero_iff.mp hy
        exact (norm_add_le x y).trans (by linarith)
      have hdiff : gx y - 1 = (g (x + y) - g x) / g x := by
        dsimp only [gx]; field_simp [hgx_pos.ne']
      rw [hdiff, abs_div, abs_of_pos hgx_pos]
      have h1 := hg_lip2 (x + y) hxy2 x hx2
      rw [add_sub_cancel_left] at h1
      have h2 : g_lo ≤ g x := hg_min hx2
      calc |g (x + y) - g x| / g x ≤ (L_g * ‖y‖) / g_lo :=
            div_le_div₀ (by positivity) h1 hg_lo_pos h2
        _ = K_g * ‖y‖ := by dsimp only [K_g]; ring
    have hS_lo_x : Metric.ball (0 : Ed) r_low ⊆ {y ∈ Metric.ball (0 : Ed) 1 | ux y < h₀x} := by
      intro y hy
      have hyn : ‖y‖ < r_low := mem_ball_zero_iff.mp hy
      have hy1 : y ∈ Metric.ball (0 : Ed) 1 := by
        rw [mem_ball_zero_iff]
        have : r_low ≤ δ_s / 2 := min_le_left _ _
        linarith
      refine ⟨hy1, ?_⟩
      dsimp only [ux, h₀x]
      refine mul_lt_mul_of_pos_left ?_ hcx_pos
      have hlip_y : u (x + y) - u x ≤ (R_lip : ℝ) * ‖y‖ := by
        have h1 := hR_lip.dist_le_mul (x + y) x
        rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left] at h1
        exact (le_abs_self _).trans h1
      have hgr_y : -⟪∇ u x, y⟫ ≤ max 0 M_gr * ‖y‖ := by
        have h1 := abs_real_inner_le_norm (∇ u x) y
        have h2 : ‖∇ u x‖ ≤ max 0 M_gr := (hM_gr x hx_half).trans (le_max_right _ _)
        have h3 := h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg y))
        linarith [(abs_le.mp h3).1]
      have hlt_h₀ : M_tot * ‖y‖ < h₀ := by
        have hr2 : r_low ≤ h₀ / M_tot := min_le_right _ _
        calc M_tot * ‖y‖ < M_tot * r_low := mul_lt_mul_of_pos_left hyn hM_tot_pos
          _ ≤ M_tot * (h₀ / M_tot) := mul_le_mul_of_nonneg_left hr2 hM_tot_pos.le
          _ = h₀ := mul_div_cancel₀ _ hM_tot_pos.ne'
      have : u (x + y) - u x - ⟪∇ u x, y⟫ ≤ M_tot * ‖y‖ := by
        dsimp only [M_tot]; nlinarith [norm_nonneg y]
      linarith
    have hS_hi_x : {y ∈ Metric.ball (0 : Ed) 1 | ux y < h₀x} ⊆ Metric.ball (0 : Ed) δ_s := by
      intro y hy
      by_contra hnot
      rw [mem_ball_zero_iff, not_lt] at hnot
      have hyn_pos : 0 < ‖y‖ := hδs_pos.trans_le hnot
      set t : ℝ := δ_s / ‖y‖
      have ht_pos : 0 < t := div_pos hδs_pos hyn_pos
      have ht_le1 : t ≤ 1 := (div_le_one hyn_pos).mpr hnot
      set w : Ed := t • y
      have hw_sph : w ∈ Metric.sphere (0 : Ed) δ_s := by
        rw [mem_sphere_zero_iff_norm]; dsimp only [w]
        rw [norm_smul, Real.norm_of_nonneg ht_pos.le, div_mul_cancel₀ _ hyn_pos.ne']
      have hDw : D_gap q₀ ≤ D_gap (x, w) := hq₀_min ⟨hx_half, hw_sph⟩
      have hconv_w : ux w ≤ t * ux y := by
        have h1 := hux_conv.2 (mem_univ (0 : Ed)) (mem_univ y) (sub_nonneg.mpr ht_le1) ht_pos.le (by ring)
        simpa [hux0, w, smul_eq_mul] using h1
      have hux_w_ge : c_x * D_gap q₀ ≤ ux w := by
        dsimp only [ux, D_gap] at hDw ⊢
        exact mul_le_mul_of_nonneg_left hDw hcx_pos.le
      have hux_y_lt : ux y < c_x * (D_gap q₀ / 2) := hy.2
      have ht_ux_lt : t * ux y < c_x * D_gap q₀ := by
        have hnn : 0 ≤ ux y := by
          have := PaperLib.MongeAmpere.inner_grad_le_sub_of_convex hux_conv
            (hux_cd.differentiable one_ne_zero 0) (y := y)
          simpa [hux0, hux_grad0] using this
        calc t * ux y ≤ 1 * ux y := mul_le_mul_of_nonneg_right ht_le1 hnn
          _ = ux y := one_mul _
          _ < c_x * (D_gap q₀ / 2) := hux_y_lt
          _ ≤ c_x * D_gap q₀ := by nlinarith [hcx_pos, hD_pos]
      linarith
    have hq_ux := hQuad (mul_pos hcx_pos hh₀_pos) hux_conv hux_cd hux0 hux_grad0 hMA_ux hgx_lip
      hS_lo_x hS_hi_x h (Metric.closedBall_subset_closedBall (min_le_right _ _) hh)
    have hcx_inv : c_x⁻¹ = (g x) ^ (((d + 1 : ℕ) : ℝ)⁻¹) := by
      dsimp only [c_x]; rw [Real.rpow_neg hgx_pos.le, inv_inv]
    have hgx_le : (g x) ^ (((d + 1 : ℕ) : ℝ)⁻¹) ≤ g_hi ^ (((d + 1 : ℕ) : ℝ)⁻¹) :=
      Real.rpow_le_rpow hgx_pos.le (hg_max hx2) (by positivity)
    have hmul := mul_le_mul_of_nonneg_left hq_ux (inv_nonneg.mpr hcx_pos.le)
    dsimp only [ux] at hmul
    rw [← mul_assoc, inv_mul_cancel₀ hcx_pos.ne', one_mul, hcx_inv] at hmul
    calc u (x + h) - u x - ⟪∇ u x, h⟫ ≤ (g x) ^ (((d + 1 : ℕ) : ℝ)⁻¹) * (C_unif * ‖h‖ ^ 2) := hmul
      _ ≤ g_hi ^ (((d + 1 : ℕ) : ℝ)⁻¹) * (C_unif * ‖h‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hgx_le (by positivity)
      _ = C_eff * ‖h‖ ^ 2 := by dsimp only [C_eff]; ring
  exact ⟨r_eff / 4, by positivity, 4 * C_eff, by positivity,
    local_lipschitz_grad_of_quad_upper hr_eff_pos hC_eff_pos hu_conv hu_cd hquad_all⟩

end UnifiedFlow.WeakRegularity
