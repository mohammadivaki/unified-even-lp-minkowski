/-
Adapted from M. N. Ivaki's Lean formalization of Iterations of curvature images,
PDE/GnomonicC11.
https://github.com/mohammadivaki/curvature-image-iterations/blob/227beb432bfb0c299e064e6afa2874f45d234097/CurvatureImageIterations/PDE/GnomonicC11.lean
-/
module

public import CurvatureImageIterations.PDE.CaffarelliStrictConvex

/-! # Lipschitz bounds on each gnomonic chart -/

@[expose] public section
noncomputable section

open scoped RealInnerProductSpace Pointwise Topology ENNReal NNReal ContDiff Gradient Matrix
  Classical
open Set Metric Filter MeasureTheory InnerProductSpace CurvatureImageIterations

namespace UnifiedFlow.WeakRegularity

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000

private lemma norm_gnomonicSphere_sub_le {m : ℕ} (x y : E m) :
    ‖(gnomonicSphere x).1 - (gnomonicSphere y).1‖ ≤ 2 * ‖x - y‖ := by
  set a : E (m + 1) := gnomonicLift x
  set b : E (m + 1) := gnomonicLift y
  have ha1 : 1 ≤ ‖a‖ := by
    rw [norm_gnomonicLift]; exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖x‖])
  have hb1 : 1 ≤ ‖b‖ := by
    rw [norm_gnomonicLift]; exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖y‖])
  have ha_pos : 0 < ‖a‖ := zero_lt_one.trans_le ha1
  have hb_pos : 0 < ‖b‖ := zero_lt_one.trans_le hb1
  have hab_diff : ‖a - b‖ = ‖x - y‖ := by
    have : a - b = gnomonicEmbed m (x - y) := by
      simp [a, b, gnomonicLift, map_sub]
    rw [this, (gnomonicEmbed m).norm_map]
  have hsplit : ‖a‖⁻¹ • a - ‖b‖⁻¹ • b =
      ‖a‖⁻¹ • (a - b) + (‖a‖⁻¹ - ‖b‖⁻¹) • b := by
    rw [smul_sub, sub_smul]; abel
  change ‖‖a‖⁻¹ • a - ‖b‖⁻¹ • b‖ ≤ 2 * ‖x - y‖
  rw [hsplit]
  have h1 : ‖‖a‖⁻¹ • (a - b)‖ ≤ ‖x - y‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha_pos.le), hab_diff]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ ha1)
  have h2 : ‖(‖a‖⁻¹ - ‖b‖⁻¹) • b‖ ≤ ‖x - y‖ := by
    rw [norm_smul, Real.norm_eq_abs, show ‖a‖⁻¹ - ‖b‖⁻¹ = (‖b‖ - ‖a‖) / (‖a‖ * ‖b‖) by
      field_simp [ha_pos.ne', hb_pos.ne'], abs_div, abs_of_pos (mul_pos ha_pos hb_pos),
      div_mul_eq_mul_div, mul_div_mul_right _ _ hb_pos.ne']
    have htri : |‖b‖ - ‖a‖| ≤ ‖a - b‖ := by
      rw [abs_sub_comm]; exact abs_norm_sub_norm_le a b
    rw [hab_diff] at htri
    calc |‖b‖ - ‖a‖| / ‖a‖ ≤ ‖x - y‖ / 1 := div_le_div₀ (norm_nonneg _) htri zero_lt_one ha1
      _ = ‖x - y‖ := div_one _
  exact (norm_add_le _ _).trans (by linarith)

theorem global_of_local {m : ℕ} (hm : 1 ≤ m)
    {L : ConvexBody (E (m + 1))} (hL : HasOriginInInterior L)
    {f_L : PosContSphere (m + 1)}
    (hfL : (mixedVolumeContext (by omega : 2 ≤ m + 1)).HasCurvatureFn L f_L)
    (hloc : ∀ Q : E (m + 1) ≃ₗᵢ[ℝ] E (m + 1), ∃ r > 0, ∃ C > 0,
      ∀ x ∈ Metric.ball (0 : E m) r, ∀ y ∈ Metric.ball (0 : E m) r,
        ‖∇ (gnomonicSupportFn L Q) y - ∇ (gnomonicSupportFn L Q) x‖ ≤ C * ‖y - x‖)
    (Q : E (m + 1) ≃ₗᵢ[ℝ] E (m + 1)) :
    ∃ L_glob > 0, ∀ x y : E m,
      ‖∇ (gnomonicSupportFn L Q) x - ∇ (gnomonicSupportFn L Q) y‖ ≤ L_glob * ‖x - y‖ := by
  -- Define the unique supporting point `suppPt v ∈ L` in each unit direction `v ∈ Sphere (m + 1)`.
  choose suppPt hsupp_mem hsupp_eq using fun v : Sphere (m + 1) => exists_mem_supportFn_eq L v.1
  -- Express `Q'⁻¹ (suppPt (Q'_sph (gnomonicSphere y)))` via `(∇ u, u - ⟪∇ u, y⟫)`.
  have hsupp_chart : ∀ (Q' : E (m + 1) ≃ₗᵢ[ℝ] E (m + 1)) (y : E m),
      let w : Sphere (m + 1) := sphereHomeomorphOfLinearIsometryEquiv Q' (gnomonicSphere y)
      gnomonicProj m (Q'.symm (suppPt w)) = ∇ (gnomonicSupportFn L Q') y ∧
      (Q'.symm (suppPt w)) (Fin.last m) =
        gnomonicSupportFn L Q' y - ⟪∇ (gnomonicSupportFn L Q') y, y⟫ := by
    intro Q' y w
    set u' := gnomonicSupportFn L Q'
    have hdiff' : Differentiable ℝ u' :=
      (contDiff_one_gnomonicSupportFn hm hL hfL Q').differentiable one_ne_zero
    have hpos := norm_gnomonicLift_pos y
    have hvec : Q' (gnomonicLift y) = ‖gnomonicLift y‖ • w.1 := by
      change Q' (gnomonicLift y) = ‖gnomonicLift y‖ • Q' (‖gnomonicLift y‖⁻¹ • gnomonicLift y)
      rw [map_smul, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
    have hp_eq : ⟪suppPt w, Q' (gnomonicLift y)⟫ = u' y := by
      change ⟪suppPt w, Q' (gnomonicLift y)⟫ = supportFn L (Q' (gnomonicLift y))
      rw [hvec, real_inner_smul_right, supportFn_smul_vec L hpos.le, hsupp_eq w]
    have hg_sub : ∀ z : E m, u' y + ⟪z - y, gnomonicProj m (Q'.symm (suppPt w))⟫ ≤ u' z := fun z => by
      have h1 : ⟪suppPt w, Q' (gnomonicLift z)⟫ ≤ u' z := inner_le_supportFn (hsupp_mem w) _
      have h2 : ⟪suppPt w, Q' (gnomonicLift z)⟫ = u' y + ⟪z - y, gnomonicProj m (Q'.symm (suppPt w))⟫ := by
        have hdiff_lift : Q' (gnomonicLift z) = Q' (gnomonicLift y) + Q' (gnomonicEmbed m (z - y)) := by
          rw [← map_add]; congr 1; simp only [gnomonicLift, map_sub]; abel
        rw [hdiff_lift, inner_add_right, hp_eq, ← Q'.symm.inner_map_map, Q'.symm_apply_apply,
          inner_gnomonicEmbed_right, real_inner_comm]
      linarith
    have hg_eq : gnomonicProj m (Q'.symm (suppPt w)) = ∇ u' y := by
      have hmem : gnomonicProj m (Q'.symm (suppPt w)) ∈
          TauCeti.subdifferential (innerₗ (E m)) (fun z => (u' z : EReal)) y := by
        rw [TauCeti.mem_subdifferential_iff_forall_toReal_add_le _
          (fun _ => EReal.coe_ne_bot _) (EReal.coe_ne_top _)]
        intro z _
        simpa only [EReal.toReal_coe, innerₗ_apply_apply] using hg_sub z
      exact (TauCeti.hasGradientAt_toReal_of_mem_subdifferential hmem
        (Eventually.of_forall fun _ => EReal.coe_ne_top _) (hdiff' y)).gradient.symm
    refine ⟨hg_eq, ?_⟩
    have hsplit : ⟪Q'.symm (suppPt w), gnomonicLift y⟫ =
        ⟪gnomonicProj m (Q'.symm (suppPt w)), y⟫ + (Q'.symm (suppPt w)) (Fin.last m) := by
      rw [gnomonicLift, inner_add_right, inner_gnomonicEmbed_right, northPoleVec,
        EuclideanSpace.inner_single_right]; simp
    have hinner_eq : ⟪Q'.symm (suppPt w), gnomonicLift y⟫ = u' y := by
      rw [← hp_eq, ← Q'.inner_map_map, Q'.apply_symm_apply]
    rw [hg_eq] at hsplit; linarith
  -- The inverse Gauss map is locally Lipschitz.
  have hloc_supp : ∀ v : Sphere (m + 1), ∃ δ > 0, ∃ K > 0,
      ∀ w₁ ∈ Metric.ball v δ, ∀ w₂ ∈ Metric.ball v δ,
        ‖suppPt w₁ - suppPt w₂‖ ≤ K * dist w₁ w₂ := by
    intro v
    obtain ⟨Qv, hQv⟩ := exists_orth_map_northPole (mem_sphere_zero_iff_norm.mp v.2)
    obtain ⟨r_loc, hr_loc, L_loc, hL_loc, hlip_grad⟩ :=
      hloc Qv
    set r₀ : ℝ := min 1 r_loc
    have hr₀_pos : 0 < r₀ := lt_min one_pos hr_loc
    obtain ⟨R_u, hR_u⟩ := lipschitz_gnomonicSupportFn L Qv
    obtain ⟨M_g, hM_g⟩ := (isCompact_closedBall (0 : E m) r₀).exists_bound_of_continuousOn
      ((toDual ℝ (E m)).symm.continuous.comp
        ((contDiff_one_gnomonicSupportFn hm hL hfL Qv).continuous_fderiv one_ne_zero)).continuousOn
    -- Choose `δ > 0` small enough that `w ∈ ball v δ` implies `Qv⁻¹ w ∈ upperHemisphere m`
    -- with last coordinate `≥ 1/2` and `gnomonicSphereInv (Qv⁻¹ w) ∈ ball 0 r₀`.
    set δ : ℝ := min (1 / 2) (r₀ / 4)
    have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
    have hinv_props : ∀ w ∈ Metric.ball v δ,
        let w' : Sphere (m + 1) := sphereHomeomorphOfLinearIsometryEquiv Qv.symm w
        (1 / 2 : ℝ) ≤ w'.1 (Fin.last m) ∧ gnomonicSphereInv w' ∈ Metric.ball (0 : E m) r₀ := by
      intro w hw w'
      have hdist : ‖w'.1 - northPoleVec m‖ < δ := by
        have h1 : dist w v < δ := Metric.mem_ball.mp hw
        change ‖w.1 - v.1‖ < δ at h1
        have h2 : w'.1 - northPoleVec m = Qv.symm (w.1 - v.1) := by
          rw [map_sub, show Qv.symm v.1 = northPoleVec m from by rw [← hQv, Qv.symm_apply_apply]]; rfl
        rw [h2, Qv.symm.norm_map]; exact h1
      have hlast_diff : |w'.1 (Fin.last m) - 1| < δ := by
        have h1 := PiLp.norm_apply_le (w'.1 - northPoleVec m) (Fin.last m)
        simpa [Real.norm_eq_abs, northPoleVec] using h1.trans_lt hdist
      have hlast_ge : (1 / 2 : ℝ) ≤ w'.1 (Fin.last m) := by
        have := (abs_lt.mp hlast_diff).1; linarith [min_le_left (1 / 2 : ℝ) (r₀ / 4)]
      refine ⟨hlast_ge, ?_⟩
      rw [mem_ball_zero_iff, gnomonicSphereInv, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (by linarith))]
      have hproj_lt : ‖gnomonicProj m w'.1‖ < δ := by
        have heq : gnomonicProj m w'.1 = gnomonicProj m (w'.1 - northPoleVec m) := by
          ext j; simp [gnomonicProj, Fin.init, northPoleVec]
        rw [heq]
        have hproj_le : ∀ z : E (m + 1), ‖gnomonicProj m z‖ ≤ ‖z‖ := fun z => by
          rw [← (gnomonicEmbed m).norm_map]
          have hsq : ‖gnomonicEmbed m (gnomonicProj m z)‖ ^ 2 ≤ ‖z‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
            have hsum_eq : ∑ i : Fin m, ‖gnomonicEmbed m (gnomonicProj m z) i.castSucc‖ ^ 2 =
                ∑ i : Fin m, ‖z i.castSucc‖ ^ 2 :=
              Finset.sum_congr rfl fun i _ => by simp [gnomonicProj, Fin.init]
            rw [hsum_eq, gnomonicEmbed_apply_last, norm_zero, zero_pow two_ne_zero, add_zero, Fin.sum_univ_castSucc]; exact le_add_of_nonneg_right (sq_nonneg ‖z (Fin.last m)‖)
          nlinarith [norm_nonneg (gnomonicEmbed m (gnomonicProj m z)), norm_nonneg z]
        exact (hproj_le _).trans_lt hdist
      have hinv_le : (w'.1 (Fin.last m))⁻¹ ≤ 2 := by
        rw [inv_le_iff_one_le_mul₀ (by linarith)]; linarith
      calc (w'.1 (Fin.last m))⁻¹ * ‖gnomonicProj m w'.1‖
          < 2 * δ := by
            have := mul_le_mul_of_nonneg_right hinv_le (norm_nonneg (gnomonicProj m w'.1))
            linarith [mul_lt_mul_of_pos_left hproj_lt zero_lt_two]
        _ ≤ r₀ := by linarith [min_le_right (1 / 2 : ℝ) (r₀ / 4)]
    -- `gnomonicSphereInv` is `6`-Lipschitz on `Qv⁻¹ '' ball v δ`.
    have hinv_lip : ∀ w₁ ∈ Metric.ball v δ, ∀ w₂ ∈ Metric.ball v δ,
        ‖gnomonicSphereInv (sphereHomeomorphOfLinearIsometryEquiv Qv.symm w₁) -
          gnomonicSphereInv (sphereHomeomorphOfLinearIsometryEquiv Qv.symm w₂)‖ ≤ 6 * dist w₁ w₂ := by
      intro w₁ hw₁ w₂ hw₂
      set a := sphereHomeomorphOfLinearIsometryEquiv Qv.symm w₁
      set b := sphereHomeomorphOfLinearIsometryEquiv Qv.symm w₂
      have ha_last : (1 / 2 : ℝ) ≤ a.1 (Fin.last m) := (hinv_props w₁ hw₁).1
      have hb_last : (1 / 2 : ℝ) ≤ b.1 (Fin.last m) := (hinv_props w₂ hw₂).1
      have hab : ‖a.1 - b.1‖ = dist w₁ w₂ := by
        change ‖Qv.symm w₁.1 - Qv.symm w₂.1‖ = ‖w₁.1 - w₂.1‖
        rw [← map_sub, Qv.symm.norm_map]
      have hproj_le : ∀ z : E (m + 1), ‖gnomonicProj m z‖ ≤ ‖z‖ := fun z => by
        rw [← (gnomonicEmbed m).norm_map]
        have hsq : ‖gnomonicEmbed m (gnomonicProj m z)‖ ^ 2 ≤ ‖z‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
          have hsum_eq : ∑ i : Fin m, ‖gnomonicEmbed m (gnomonicProj m z) i.castSucc‖ ^ 2 =
              ∑ i : Fin m, ‖z i.castSucc‖ ^ 2 :=
            Finset.sum_congr rfl fun i _ => by simp [gnomonicProj, Fin.init]
          rw [hsum_eq, gnomonicEmbed_apply_last, norm_zero, zero_pow two_ne_zero, add_zero, Fin.sum_univ_castSucc]; exact le_add_of_nonneg_right (sq_nonneg ‖z (Fin.last m)‖)
        nlinarith [norm_nonneg (gnomonicEmbed m (gnomonicProj m z)), norm_nonneg z]
      have hsplit : gnomonicSphereInv a - gnomonicSphereInv b =
          (a.1 (Fin.last m))⁻¹ • gnomonicProj m (a.1 - b.1) +
            ((a.1 (Fin.last m))⁻¹ - (b.1 (Fin.last m))⁻¹) • gnomonicProj m b.1 := by
        simp only [gnomonicSphereInv, map_sub, smul_sub, sub_smul]; abel
      rw [hsplit]
      have h1 : ‖(a.1 (Fin.last m))⁻¹ • gnomonicProj m (a.1 - b.1)‖ ≤ 2 * dist w₁ w₂ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith))]
        have hinv : (a.1 (Fin.last m))⁻¹ ≤ 2 := by rw [inv_le_iff_one_le_mul₀ (by linarith)]; linarith
        calc (a.1 (Fin.last m))⁻¹ * ‖gnomonicProj m (a.1 - b.1)‖
            ≤ 2 * ‖a.1 - b.1‖ := mul_le_mul hinv (hproj_le _) (norm_nonneg _) zero_le_two
          _ = 2 * dist w₁ w₂ := by rw [hab]
      have h2 : ‖((a.1 (Fin.last m))⁻¹ - (b.1 (Fin.last m))⁻¹) • gnomonicProj m b.1‖ ≤ 4 * dist w₁ w₂ := by
        have ha_pos : 0 < a.1 (Fin.last m) := lt_of_lt_of_le (by norm_num) ha_last
        have hb_pos : 0 < b.1 (Fin.last m) := lt_of_lt_of_le (by norm_num) hb_last
        rw [norm_smul, Real.norm_eq_abs,
          show (a.1 (Fin.last m))⁻¹ - (b.1 (Fin.last m))⁻¹ =
            (b.1 (Fin.last m) - a.1 (Fin.last m)) / (a.1 (Fin.last m) * b.1 (Fin.last m)) by
              field_simp [ha_pos.ne', hb_pos.ne'],
          abs_div, abs_of_pos (mul_pos ha_pos hb_pos)]
        have hnum : |b.1 (Fin.last m) - a.1 (Fin.last m)| ≤ dist w₁ w₂ := by
          rw [abs_sub_comm, ← hab]
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (a.1 - b.1) (Fin.last m)
        have hden : (1 / 4 : ℝ) ≤ a.1 (Fin.last m) * b.1 (Fin.last m) := by nlinarith
        have hpb : ‖gnomonicProj m b.1‖ ≤ 1 := by
          exact (hproj_le b.1).trans (mem_sphere_zero_iff_norm.mp b.2).le
        calc |b.1 (Fin.last m) - a.1 (Fin.last m)| / (a.1 (Fin.last m) * b.1 (Fin.last m)) *
              ‖gnomonicProj m b.1‖
            ≤ (dist w₁ w₂ / (1 / 4 : ℝ)) * 1 :=
              mul_le_mul (div_le_div₀ dist_nonneg hnum (by norm_num) hden) hpb (norm_nonneg _) (by positivity)
          _ = 4 * dist w₁ w₂ := by ring
      exact (norm_add_le _ _).trans (by linarith)
    set K_v : ℝ := 6 * (L_loc + (R_u : ℝ) + L_loc + max 0 M_g) + 1
    refine ⟨δ, hδ_pos, K_v, by
      have : 0 ≤ (R_u : ℝ) := NNReal.coe_nonneg _
      have : 0 ≤ max 0 M_g := le_max_left _ _
      dsimp only [K_v]; linarith, fun w₁ hw₁ w₂ hw₂ => ?_⟩
    set y₁ := gnomonicSphereInv (sphereHomeomorphOfLinearIsometryEquiv Qv.symm w₁)
    set y₂ := gnomonicSphereInv (sphereHomeomorphOfLinearIsometryEquiv Qv.symm w₂)
    have hy₁_in : y₁ ∈ Metric.ball (0 : E m) r₀ := (hinv_props w₁ hw₁).2
    have hy₂_in : y₂ ∈ Metric.ball (0 : E m) r₀ := (hinv_props w₂ hw₂).2
    have hw₁_eq : sphereHomeomorphOfLinearIsometryEquiv Qv (gnomonicSphere y₁) = w₁ := by
      have hu1 : sphereHomeomorphOfLinearIsometryEquiv Qv.symm w₁ ∈ upperHemisphere m := by
        change 0 < (sphereHomeomorphOfLinearIsometryEquiv Qv.symm w₁).1 (Fin.last m)
        linarith [(hinv_props w₁ hw₁).1]
      rw [gnomonicSphere_gnomonicSphereInv hu1]; ext; simp [sphereHomeomorphOfLinearIsometryEquiv]
    have hw₂_eq : sphereHomeomorphOfLinearIsometryEquiv Qv (gnomonicSphere y₂) = w₂ := by
      have hu2 : sphereHomeomorphOfLinearIsometryEquiv Qv.symm w₂ ∈ upperHemisphere m := by
        change 0 < (sphereHomeomorphOfLinearIsometryEquiv Qv.symm w₂).1 (Fin.last m)
        linarith [(hinv_props w₂ hw₂).1]
      rw [gnomonicSphere_gnomonicSphereInv hu2]; ext; simp [sphereHomeomorphOfLinearIsometryEquiv]
    obtain ⟨hp1, hl1⟩ := hsupp_chart Qv y₁
    obtain ⟨hp2, hl2⟩ := hsupp_chart Qv y₂
    rw [hw₁_eq] at hp1 hl1; rw [hw₂_eq] at hp2 hl2
    have hsplit_norm : ∀ z : E (m + 1), ‖z‖ ≤ ‖gnomonicProj m z‖ + |z (Fin.last m)| := fun z => by
      have hsq : ‖z‖ ^ 2 = ‖gnomonicProj m z‖ ^ 2 + |z (Fin.last m)| ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc,
          Real.norm_eq_abs, sq_abs]
        rfl
      nlinarith [norm_nonneg z, norm_nonneg (gnomonicProj m z), abs_nonneg (z (Fin.last m))]
    have hnorm_eq : ‖suppPt w₁ - suppPt w₂‖ = ‖Qv.symm (suppPt w₁) - Qv.symm (suppPt w₂)‖ := by
      rw [← map_sub, Qv.symm.norm_map]
    rw [hnorm_eq]
    have h1 := hsplit_norm (Qv.symm (suppPt w₁) - Qv.symm (suppPt w₂))
    rw [map_sub, hp1, hp2, PiLp.sub_apply, hl1, hl2] at h1
    have hgrad_d : ‖∇ (gnomonicSupportFn L Qv) y₁ - ∇ (gnomonicSupportFn L Qv) y₂‖ ≤ L_loc * ‖y₁ - y₂‖ := by
      rw [norm_sub_rev, norm_sub_rev y₁ y₂]
      exact hlip_grad y₁ (Metric.ball_subset_ball (min_le_right _ _) hy₁_in)
        y₂ (Metric.ball_subset_ball (min_le_right _ _) hy₂_in)
    have hu_d : |gnomonicSupportFn L Qv y₁ - gnomonicSupportFn L Qv y₂| ≤ (R_u : ℝ) * ‖y₁ - y₂‖ := by
      simpa [Real.dist_eq, dist_eq_norm] using hR_u.dist_le_mul y₁ y₂
    have hinner_d : |⟪∇ (gnomonicSupportFn L Qv) y₁, y₁⟫ - ⟪∇ (gnomonicSupportFn L Qv) y₂, y₂⟫| ≤
        (L_loc + max 0 M_g) * ‖y₁ - y₂‖ := by
      have hsplit_i : ⟪∇ (gnomonicSupportFn L Qv) y₁, y₁⟫ - ⟪∇ (gnomonicSupportFn L Qv) y₂, y₂⟫ =
          ⟪∇ (gnomonicSupportFn L Qv) y₁ - ∇ (gnomonicSupportFn L Qv) y₂, y₁⟫ +
          ⟪∇ (gnomonicSupportFn L Qv) y₂, y₁ - y₂⟫ := by
        rw [inner_sub_left, inner_sub_right]; ring
      rw [hsplit_i]
      have ha : |⟪∇ (gnomonicSupportFn L Qv) y₁ - ∇ (gnomonicSupportFn L Qv) y₂, y₁⟫| ≤
          L_loc * ‖y₁ - y₂‖ := by
        have hy₁_le1 : ‖y₁‖ ≤ 1 := (mem_ball_zero_iff.mp hy₁_in).le.trans (min_le_left _ _)
        calc _ ≤ ‖∇ (gnomonicSupportFn L Qv) y₁ - ∇ (gnomonicSupportFn L Qv) y₂‖ * ‖y₁‖ :=
              abs_real_inner_le_norm _ _
          _ ≤ (L_loc * ‖y₁ - y₂‖) * 1 := mul_le_mul hgrad_d hy₁_le1 (norm_nonneg _) (by positivity)
          _ = L_loc * ‖y₁ - y₂‖ := mul_one _
      have hb : |⟪∇ (gnomonicSupportFn L Qv) y₂, y₁ - y₂⟫| ≤ max 0 M_g * ‖y₁ - y₂‖ :=
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right
            ((hM_g y₂ (Metric.ball_subset_closedBall hy₂_in)).trans (le_max_right _ _)) (norm_nonneg _))
      exact (abs_add_le _ _).trans (by linarith)
    have hlast_d : |(gnomonicSupportFn L Qv y₁ - ⟪∇ (gnomonicSupportFn L Qv) y₁, y₁⟫) -
        (gnomonicSupportFn L Qv y₂ - ⟪∇ (gnomonicSupportFn L Qv) y₂, y₂⟫)| ≤
        ((R_u : ℝ) + L_loc + max 0 M_g) * ‖y₁ - y₂‖ := by
      have heq : (gnomonicSupportFn L Qv y₁ - ⟪∇ (gnomonicSupportFn L Qv) y₁, y₁⟫) -
          (gnomonicSupportFn L Qv y₂ - ⟪∇ (gnomonicSupportFn L Qv) y₂, y₂⟫) =
          (gnomonicSupportFn L Qv y₁ - gnomonicSupportFn L Qv y₂) -
          (⟪∇ (gnomonicSupportFn L Qv) y₁, y₁⟫ - ⟪∇ (gnomonicSupportFn L Qv) y₂, y₂⟫) := by ring
      rw [heq]; exact (abs_sub _ _).trans (by linarith)
    have htot_y : ‖Qv.symm (suppPt w₁) - Qv.symm (suppPt w₂)‖ ≤
        (L_loc + (R_u : ℝ) + L_loc + max 0 M_g) * ‖y₁ - y₂‖ := by linarith
    have hy_lip := hinv_lip w₁ hw₁ w₂ hw₂
    have hcoeff_nn : 0 ≤ L_loc + (R_u : ℝ) + L_loc + max 0 M_g := by
      have : 0 ≤ (R_u : ℝ) := NNReal.coe_nonneg _
      have : 0 ≤ max 0 M_g := le_max_left _ _
      linarith
    calc ‖Qv.symm (suppPt w₁) - Qv.symm (suppPt w₂)‖
        ≤ (L_loc + (R_u : ℝ) + L_loc + max 0 M_g) * (6 * dist w₁ w₂) :=
          htot_y.trans (mul_le_mul_of_nonneg_left hy_lip hcoeff_nn)
      _ ≤ K_v * dist w₁ w₂ := by
          dsimp only [K_v]; nlinarith [dist_nonneg (x := w₁) (y := w₂)]
  -- Use a finite cover of the sphere to obtain a global bound.
  have : CompactSpace (Sphere (m + 1)) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E (m + 1)) 1)
  have hcomp_sph : IsCompact (Set.univ : Set (Sphere (m + 1))) := isCompact_univ
  choose δ_f hδ_f_pos K_f hK_f_pos hlip_f using hloc_supp
  obtain ⟨t, ht_cov⟩ := hcomp_sph.elim_nhds_subcover (fun v => Metric.ball v (δ_f v / 2))
    (fun v _ => Metric.ball_mem_nhds v (half_pos (hδ_f_pos v)))
  have ht_ne : t.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hv₀ : (⟨northPoleVec m, by simp [northPoleVec]⟩ : Sphere (m + 1)) ∈
        ⋃ v ∈ t, Metric.ball v (δ_f v / 2) := ht_cov.2 (mem_univ _)
    simp [hemp] at hv₀
  set δ_min : ℝ := t.inf' ht_ne (fun v => δ_f v / 2)
  have hδ_min_pos : 0 < δ_min := (Finset.lt_inf'_iff ht_ne).mpr fun v _ => half_pos (hδ_f_pos v)
  set K_max : ℝ := t.sup' ht_ne K_f
  have hK_max_pos : 0 < K_max := by
    obtain ⟨v₀, hv₀⟩ := ht_ne; exact (hK_f_pos v₀).trans_le (Finset.le_sup' K_f hv₀)
  obtain ⟨R_L, hR_L_pos, hR_L⟩ := L.isBounded.exists_pos_norm_le
  set L_supp : ℝ := max K_max (2 * R_L / δ_min)
  have hL_supp_pos : 0 < L_supp := lt_of_lt_of_le hK_max_pos (le_max_left _ _)
  have hsupp_glob : ∀ w₁ w₂ : Sphere (m + 1), ‖suppPt w₁ - suppPt w₂‖ ≤ L_supp * dist w₁ w₂ := by
    intro w₁ w₂
    by_cases hclose : dist w₁ w₂ < δ_min
    · have hw₁_mem : w₁ ∈ ⋃ v ∈ t, Metric.ball v (δ_f v / 2) := ht_cov.2 (mem_univ w₁)
      simp only [Set.mem_iUnion, exists_prop] at hw₁_mem
      obtain ⟨v, hvt, hw₁_ball⟩ := hw₁_mem
      have hδ_le : δ_min ≤ δ_f v / 2 := Finset.inf'_le (fun u => δ_f u / 2) hvt
      have hw₁_v : w₁ ∈ Metric.ball v (δ_f v) := Metric.ball_subset_ball (by linarith [hδ_f_pos v]) hw₁_ball
      have hw₂_v : w₂ ∈ Metric.ball v (δ_f v) := by
        rw [Metric.mem_ball]
        have h1 : dist w₁ v < δ_f v / 2 := Metric.mem_ball.mp hw₁_ball
        have h2 : dist w₂ w₁ < δ_f v / 2 := by rw [dist_comm]; exact hclose.trans_le hδ_le
        linarith [dist_triangle w₂ w₁ v]
      have hKv : K_f v ≤ L_supp := (Finset.le_sup' K_f hvt).trans (le_max_left _ _)
      exact (hlip_f v w₁ hw₁_v w₂ hw₂_v).trans (mul_le_mul_of_nonneg_right hKv dist_nonneg)
    · push Not at hclose
      have hbd : ‖suppPt w₁ - suppPt w₂‖ ≤ 2 * R_L :=
        (norm_sub_le _ _).trans (by linarith [hR_L _ (hsupp_mem w₁), hR_L _ (hsupp_mem w₂)])
      calc ‖suppPt w₁ - suppPt w₂‖ ≤ 2 * R_L := hbd
        _ = (2 * R_L / δ_min) * δ_min := (div_mul_cancel₀ _ hδ_min_pos.ne').symm
        _ ≤ (2 * R_L / δ_min) * dist w₁ w₂ := mul_le_mul_of_nonneg_left hclose (by positivity)
        _ ≤ L_supp * dist w₁ w₂ := mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg
  -- The gradient is globally Lipschitz on each chart.
  refine ⟨2 * L_supp, by positivity, fun x y => ?_⟩
  set wx := sphereHomeomorphOfLinearIsometryEquiv Q (gnomonicSphere x)
  set wy := sphereHomeomorphOfLinearIsometryEquiv Q (gnomonicSphere y)
  have hgx := (hsupp_chart Q x).1
  have hgy := (hsupp_chart Q y).1
  rw [← hgx, ← hgy, ← map_sub]
  have hproj_le : ∀ z : E (m + 1), ‖gnomonicProj m z‖ ≤ ‖z‖ := fun z => by
    rw [← (gnomonicEmbed m).norm_map]
    have hsq : ‖gnomonicEmbed m (gnomonicProj m z)‖ ^ 2 ≤ ‖z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
      have hsum_eq : ∑ i : Fin m, ‖gnomonicEmbed m (gnomonicProj m z) i.castSucc‖ ^ 2 =
          ∑ i : Fin m, ‖z i.castSucc‖ ^ 2 :=
        Finset.sum_congr rfl fun i _ => by simp [gnomonicProj, Fin.init]
      rw [hsum_eq, gnomonicEmbed_apply_last, norm_zero, zero_pow two_ne_zero, add_zero, Fin.sum_univ_castSucc]; exact le_add_of_nonneg_right (sq_nonneg ‖z (Fin.last m)‖)
    nlinarith [norm_nonneg (gnomonicEmbed m (gnomonicProj m z)), norm_nonneg z]
  have hdist_w : dist wx wy ≤ 2 * ‖x - y‖ := by
    change ‖Q (gnomonicSphere x).1 - Q (gnomonicSphere y).1‖ ≤ 2 * ‖x - y‖
    rw [← map_sub, Q.norm_map]
    exact norm_gnomonicSphere_sub_le x y
  calc ‖gnomonicProj m (Q.symm (suppPt wx) - Q.symm (suppPt wy))‖
      ≤ ‖Q.symm (suppPt wx) - Q.symm (suppPt wy)‖ := hproj_le _
    _ = ‖suppPt wx - suppPt wy‖ := by rw [← map_sub, Q.symm.norm_map]
    _ ≤ L_supp * dist wx wy := hsupp_glob wx wy
    _ ≤ L_supp * (2 * ‖x - y‖) := mul_le_mul_of_nonneg_left hdist_w hL_supp_pos.le
    _ = (2 * L_supp) * ‖x - y‖ := by ring

end UnifiedFlow.WeakRegularity
