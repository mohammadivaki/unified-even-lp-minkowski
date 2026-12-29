/-
Adapted from M. N. Ivaki's Lean formalization of Iterations of curvature images,
PDE/CaffarelliSmoothness.
https://github.com/mohammadivaki/curvature-image-iterations/blob/227beb432bfb0c299e064e6afa2874f45d234097/CurvatureImageIterations/PDE/CaffarelliSmoothness.lean
-/
module

public import CurvatureImageIterations.PDE.CaffarelliStrictConvex
public import UnifiedFlow.WeakRegularityChart

/-! # Smoothness and positive Gauss curvature -/

@[expose] public section
noncomputable section

open scoped RealInnerProductSpace Pointwise Topology ENNReal NNReal ContDiff Gradient Classical
open Set Metric Filter MeasureTheory InnerProductSpace CurvatureImageIterations

namespace UnifiedFlow.WeakRegularity

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000

theorem patch_of_charts {m : ℕ}
    {L : ConvexBody (E (m+1))} (hL : HasOriginInInterior L)
    {p : ℝ} {w : E (m+1) → ℝ}
    (hcharts : ∀ Q : E (m + 1) ≃ₗᵢ[ℝ] E (m + 1),
      let u := gnomonicSupportFn L Q
      ContDiff ℝ ∞ u ∧
      (∀ y : E m, ∀ v : E m, v ≠ 0 → 0 < ⟪fderiv ℝ (∇ u) y v, v⟫) ∧
      (∀ y : E m, (fderiv ℝ (∇ u) y).det =
        factor w Q y * (1 + ‖y‖ ^ 2) ^ (-(((m : ℝ) + 1 + p) / 2)) * (u y) ^ (p - 1))) :
    L.IsSmoothStrictlyConvex ∧
    ∀ x : Sphere (m+1), L.gaussCurvature x = (w x.1)⁻¹ * (L.innerSupportFun x.1) ^ (1 - p) := by
  -- On the open half-space `U_Q = {w | 0 < (Q⁻¹ w)_last}`, `h_L` is a smooth expression
  -- of `gnomonicSupportFn L Q`.
  have hchart_formula : ∀ (Q : E (m + 1) ≃ₗᵢ[ℝ] E (m + 1)) (w : E (m + 1)),
      0 < (Q.symm w) (Fin.last m) →
      L.innerSupportFun w =
        (Q.symm w) (Fin.last m) *
          gnomonicSupportFn L Q (((Q.symm w) (Fin.last m))⁻¹ • gnomonicProj m (Q.symm w)) := by
    intro Q w hw
    set t : ℝ := (Q.symm w) (Fin.last m)
    set y : E m := t⁻¹ • gnomonicProj m (Q.symm w)
    have hlift : t • Q (gnomonicLift y) = w := by
      rw [← map_smul]
      apply Q.symm.injective
      rw [Q.symm_apply_apply]
      ext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [gnomonicLift, t]
      · simp [gnomonicLift, y, gnomonicProj, Fin.init, mul_inv_cancel_left₀ hw.ne']
    conv_lhs => rw [← hlift]
    rw [L.innerSupportFun_smul_of_nonneg _ hw.le, gnomonicSupportFn, supportFn_eq_innerSupportFun]
  -- 1. `ContDiffOn ℝ ∞ L.innerSupportFun {0}ᶜ`.
  have hh_cd_inf : ContDiffOn ℝ ∞ L.innerSupportFun ({0}ᶜ : Set (E (m + 1))) := by
    intro z hz
    have hz_ne : z ≠ 0 := hz
    have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
    set e : E (m + 1) := ‖z‖⁻¹ • z
    have he_norm : ‖e‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hzn.le), inv_mul_cancel₀ hzn.ne']
    obtain ⟨Q, hQ⟩ := exists_orth_map_northPole he_norm
    obtain ⟨hu_cd, _, _⟩ := hcharts Q
    let UQ : Set (E (m + 1)) := {w | 0 < (Q.symm w) (Fin.last m)}
    have hUQ_open : IsOpen UQ :=
      isOpen_lt continuous_const ((PiLp.continuous_apply 2 _ (Fin.last m)).comp Q.symm.continuous)
    have hz_UQ : z ∈ UQ := by
      change 0 < (Q.symm z) (Fin.last m)
      have hQz : Q.symm z = ‖z‖ • northPoleVec m := by
        apply Q.injective; rw [Q.apply_symm_apply, map_smul, hQ]
        dsimp only [e]; rw [smul_smul, mul_inv_cancel₀ hzn.ne', one_smul]
      rw [hQz]; simp [hzn]
    let coord : E (m + 1) →L[ℝ] ℝ := EuclideanSpace.proj (Fin.last m) |>.comp Q.symm.toContinuousLinearMap
    let proj : E (m + 1) →L[ℝ] E m := (gnomonicProj m).toContinuousLinearMap.comp Q.symm.toContinuousLinearMap
    have hcoord_ne : ∀ w ∈ UQ, coord w ≠ 0 := fun w hw => ne_of_gt hw
    have hF_cd : ContDiffOn ℝ ∞
        (fun w => coord w * gnomonicSupportFn L Q ((coord w)⁻¹ • proj w)) UQ := by
      have hinv : ContDiffOn ℝ ∞ (fun w => (coord w)⁻¹) UQ :=
        coord.contDiff.contDiffOn.inv hcoord_ne
      have harg : ContDiffOn ℝ ∞ (fun w => (coord w)⁻¹ • proj w) UQ :=
        hinv.smul proj.contDiff.contDiffOn
      exact coord.contDiff.contDiffOn.mul (hu_cd.comp_contDiffOn harg)
    have hcongr : L.innerSupportFun =ᶠ[𝓝 z]
        fun w => coord w * gnomonicSupportFn L Q ((coord w)⁻¹ • proj w) := by
      filter_upwards [hUQ_open.mem_nhds hz_UQ] with w hw
      exact hchart_formula Q w hw
    exact ((hF_cd.contDiffAt (hUQ_open.mem_nhds hz_UQ)).congr_of_eventuallyEq hcongr).contDiffWithinAt
  have hh_cd2 : ContDiffOn ℝ 2 L.innerSupportFun ({0}ᶜ : Set (E (m + 1))) :=
    hh_cd_inf.of_le (by simp)
  -- 2. For every `x ∈ Sphere (m + 1)`, relate `D² u_{L,Q}(0)` to `D² h_L(x)` on `(ℝ ∙ x)ᗮ`.
  have hpoint : ∀ x : Sphere (m + 1),
      (∀ v : (ℝ ∙ x.1)ᗮ, v ≠ 0 → 0 < ⟪fderiv ℝ (∇ L.innerSupportFun) x.1 v.1, v.1⟫) ∧
      L.gaussCurvature x = (w x.1)⁻¹ * (L.innerSupportFun x.1) ^ (1 - p) := by
    intro x
    obtain ⟨Q, hQ⟩ := exists_orth_map_northPole (mem_sphere_zero_iff_norm.mp x.2)
    obtain ⟨hu_cd, hu_pd, hu_det⟩ := hcharts Q
    let u := gnomonicSupportFn L Q
    have hu_eq : u = fun y => L.innerSupportFun (Q (gnomonicLift y)) := funext fun y => by
      dsimp only [u, gnomonicSupportFn]; exact supportFn_eq_innerSupportFun L _
    have hQlift0 : Q (gnomonicLift (0 : E m)) = x.1 := by
      rw [gnomonicLift, map_zero, zero_add, hQ]
    have hQlift_ne : ∀ y : E m, Q (gnomonicLift y) ≠ 0 := fun y => by
      intro h0; exact gnomonicLift_ne_zero y (by simpa using congrArg Q.symm h0)
    -- `∇ u y = gnomonicProj m (Q.symm (∇ h_L (Q (gnomonicLift y))))`.
    have hgrad_u : ∇ u = fun y => gnomonicProj m (Q.symm (∇ L.innerSupportFun (Q (gnomonicLift y)))) := by
      funext y
      have hdiff_h : DifferentiableAt ℝ L.innerSupportFun (Q (gnomonicLift y)) :=
        (hh_cd2.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds (hQlift_ne y))).differentiableAt (by norm_num)
      have hfd_u : HasFDerivAt u
          ((fderiv ℝ L.innerSupportFun (Q (gnomonicLift y))).comp
            (Q.toContinuousLinearMap.comp (gnomonicEmbed m).toContinuousLinearMap)) y := by
        rw [hu_eq]
        exact hdiff_h.hasFDerivAt.comp y
          (Q.toContinuousLinearMap.hasFDerivAt.comp y (hasFDerivAt_gnomonicLift y))
      have hgr_at : HasGradientAt u
          (gnomonicProj m (Q.symm (∇ L.innerSupportFun (Q (gnomonicLift y))))) y := by
        rw [hasGradientAt_iff_hasFDerivAt]
        convert hfd_u using 1
        ext v
        simp only [toDual_apply_apply, ContinuousLinearMap.comp_apply,
          LinearIsometry.coe_toContinuousLinearMap,
          ← inner_gnomonicEmbed_right]
        rw [← Q.inner_map_map, Q.apply_symm_apply]
        have hgh := hdiff_h.hasGradientAt.hasFDerivAt.fderiv
        rw [hgh]; rfl
      exact hgr_at.gradient
    -- Differentiate `∇ u` at `y = 0`.
    have hgrad_h_diff : DifferentiableAt ℝ (∇ L.innerSupportFun) x.1 := by
      have h1 : ContDiffOn ℝ 1 (∇ L.innerSupportFun) ({0}ᶜ : Set (E (m + 1))) :=
        (toDual ℝ (E (m + 1))).symm.contDiff.comp_contDiffOn
          (hh_cd2.fderiv_of_isOpen isClosed_singleton.isOpen_compl le_rfl)
      have hx_ne : x.1 ≠ 0 := fun h0 => by
        have := mem_sphere_zero_iff_norm.mp x.2; rw [h0, norm_zero] at this; norm_num at this
      exact (h1.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hx_ne)).differentiableAt one_ne_zero
    have hfd_grad_u : fderiv ℝ (∇ u) 0 =
        (gnomonicProj m).toContinuousLinearMap.comp
          (Q.symm.toContinuousLinearMap.comp
            ((fderiv ℝ (∇ L.innerSupportFun) x.1).comp
              (Q.toContinuousLinearMap.comp (gnomonicEmbed m).toContinuousLinearMap))) := by
      rw [hgrad_u]
      have hgr0 : HasFDerivAt (∇ L.innerSupportFun) (fderiv ℝ (∇ L.innerSupportFun) x.1)
          (Q (gnomonicLift (0 : E m))) := by
        rw [hQlift0]; exact hgrad_h_diff.hasFDerivAt
      have h1 := ((gnomonicProj m).toContinuousLinearMap.hasFDerivAt.comp (0 : E m)
        (Q.symm.toContinuousLinearMap.hasFDerivAt.comp (0 : E m)
          (hgr0.comp (0 : E m)
            (Q.toContinuousLinearMap.hasFDerivAt.comp (0 : E m) (hasFDerivAt_gnomonicLift 0))))).fderiv
      exact h1
    -- Isometric equivalence `Φ : E m ≃ₗ[ℝ] (ℝ ∙ x.1)ᗮ` sending `y ↦ Q (gnomonicEmbed m y)`.
    have hmem_orth : ∀ y : E m, Q (gnomonicEmbed m y) ∈ (ℝ ∙ x.1)ᗮ := fun y => by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, ← hQ, Q.inner_map_map,
        real_inner_comm, inner_gnomonicEmbed_northPoleVec]
    have hproj_inv : ∀ v : (ℝ ∙ x.1)ᗮ, Q (gnomonicEmbed m (gnomonicProj m (Q.symm v.1))) = v.1 := fun v => by
      have hlast : (Q.symm v.1) (Fin.last m) = 0 := by
        set v0 : E (m + 1) := v.1
        have h1 : ⟪x.1, v0⟫ = 0 :=
          Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.2
        rw [← hQ, ← Q.symm.inner_map_map, Q.symm_apply_apply, northPoleVec,
          EuclideanSpace.inner_single_left] at h1
        simpa using h1
      apply Q.symm.injective
      rw [Q.symm_apply_apply]
      ext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [hlast]
      · simp [gnomonicProj, Fin.init]
    let Φ : E m ≃ₗ[ℝ] (ℝ ∙ x.1)ᗮ :=
      { toFun := fun y => ⟨Q (gnomonicEmbed m y), hmem_orth y⟩
        invFun := fun v => gnomonicProj m (Q.symm v.1)
        map_add' := fun a b => by ext; simp
        map_smul' := fun r a => by ext; simp
        left_inv := fun y => by simp
        right_inv := fun v => Subtype.ext (hproj_inv v) }
    have hinner_eq : ∀ y₁ y₂ : E m,
        ⟪fderiv ℝ (∇ u) 0 y₁, y₂⟫ = ⟪fderiv ℝ (∇ L.innerSupportFun) x.1 (Φ y₁).1, (Φ y₂).1⟫ := by
      intro y₁ y₂
      rw [hfd_grad_u]
      simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
        LinearIsometry.coe_toContinuousLinearMap, ← inner_gnomonicEmbed_right]
      rw [← Q.inner_map_map]
      change ⟪Q (Q.symm (fderiv ℝ (∇ L.innerSupportFun) x.1 (Q (gnomonicEmbed m y₁)))),
        Q (gnomonicEmbed m y₂)⟫ = _
      rw [Q.apply_symm_apply]; rfl
    constructor
    · -- Positivity of tangential Hessian at `x`.
      intro v hv
      set y := Φ.symm v
      have hy_ne : y ≠ 0 := fun h0 => hv (by simpa [y] using congrArg Φ h0)
      have hΦy : (Φ y).1 = v.1 := congrArg Subtype.val (Φ.apply_symm_apply v)
      rw [← hΦy, ← hinner_eq y y]
      exact hu_pd 0 y hy_ne
    · -- Determinant equality `det (tangentialHessian h_L x) = det (fderiv (∇ u) 0)`.
      have hconj : (fderiv ℝ (∇ u) 0).toLinearMap =
          Φ.symm.toLinearMap.comp
            ((ConvexBody.tangentialHessian L.innerSupportFun x.1).comp Φ.toLinearMap) := by
        refine LinearMap.ext fun y => ?_
        apply ext_inner_right ℝ
        intro z
        rw [ContinuousLinearMap.coe_coe, hinner_eq y z]
        have htang := ConvexBody.inner_tangentialHessian_eq L.innerSupportFun x.1 (Φ y) (Φ z)
        rw [← htang]
        have hΦ_inner : ∀ a b : (ℝ ∙ x.1)ᗮ, ⟪a, b⟫ = ⟪Φ.symm a, Φ.symm b⟫ := fun a b => by
          have ha := hproj_inv a; have hb := hproj_inv b
          change ⟪a.1, b.1⟫ = ⟪gnomonicProj m (Q.symm a.1), gnomonicProj m (Q.symm b.1)⟫
          conv_lhs => rw [← ha, ← hb]
          rw [Q.inner_map_map, (gnomonicEmbed m).inner_map_map]
        rw [hΦ_inner, Φ.symm_apply_apply]
        rfl
      have hdet_eq : (fderiv ℝ (∇ u) 0).det =
          LinearMap.det (ConvexBody.tangentialHessian L.innerSupportFun x.1) := by
        change LinearMap.det (fderiv ℝ (∇ u) 0).toLinearMap = _
        rw [hconj]
        exact LinearMap.det_conj (ConvexBody.tangentialHessian L.innerSupportFun x.1) Φ.symm
      have hdet0 := hu_det 0
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
        Real.one_rpow, mul_one] at hdet0
      change (fderiv ℝ (∇ u) 0).det = factor w Q 0 * (u 0) ^ (p - 1) at hdet0
      have hu0 : u 0 = L.innerSupportFun x.1 := by
        rw [hu_eq]; exact congrArg L.innerSupportFun hQlift0
      rw [hu0, hdet_eq, factor_zero, hQ] at hdet0
      rw [ConvexBody.gaussCurvature_def, hdet0, mul_inv]
      have hx_pos : 0 < L.innerSupportFun x.1 := by
        rw [← supportFn_eq_innerSupportFun]
        exact supportOnSphere_pos_of_hasOriginInInterior hL x
      rw [← Real.rpow_neg hx_pos.le, show -(p - 1) = 1 - p by ring]
  rw [ConvexBody.isSmoothStrictlyConvex_def,ConvexBody.isC2Plus_def]
  exact ⟨⟨hh_cd_inf, ⟨hh_cd2, fun x => (hpoint x).1⟩⟩, fun x => (hpoint x).2⟩

end UnifiedFlow.WeakRegularity
