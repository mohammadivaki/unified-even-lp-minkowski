/-
Adapted from M. N. Ivaki's Lean formalization of Iterations of curvature images,
PDE/CaffarelliSmoothness.
https://github.com/mohammadivaki/curvature-image-iterations/blob/227beb432bfb0c299e064e6afa2874f45d234097/CurvatureImageIterations/PDE/CaffarelliSmoothness.lean
-/
module

public import UnifiedFlow.WeakRegularityGlobal
public import UnifiedFlow.WeakRegularityLocal
public import UnifiedFlow.WeakRegularityPatch
public import CurvatureImageIterations.PDE.CaffarelliSmoothness

/-! # Interior regularity and elliptic bootstrapping -/

@[expose] public section
noncomputable section

open scoped RealInnerProductSpace Pointwise Topology ENNReal NNReal ContDiff Gradient Matrix
  Matrix.Norms.Operator Classical
open Set Metric Filter MeasureTheory InnerProductSpace CurvatureImageIterations

namespace UnifiedFlow.WeakRegularity

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000

theorem smooth_gnomonic {m : ℕ} (hm : 1 ≤ m)
    {L : ConvexBody (E (m + 1))} (hL : HasOriginInInterior L)
    {f_L : PosContSphere (m + 1)} {p : ℝ} {w : E (m + 1) → ℝ}
    (hw : ∀ v : Sphere (m + 1), 0 < w v.1)
    (hs : ∀ v : Sphere (m + 1), ContDiffAt ℝ ∞ w v.1)
    (hfL : (mixedVolumeContext (by omega : 2 ≤ m + 1)).HasCurvatureFn L f_L)
    (hsol : ∀ u : Sphere (m + 1), f_L u = w u.1 * (supportOnSphere L u) ^ (p - 1))
    (Q : E (m + 1) ≃ₗᵢ[ℝ] E (m + 1)) :
    let u := gnomonicSupportFn L Q
    ContDiff ℝ ∞ u ∧
    (∀ y : E m, ∀ v : E m, v ≠ 0 → 0 < ⟪fderiv ℝ (∇ u) y v, v⟫) ∧
    (∀ y : E m, (fderiv ℝ (∇ u) y).det =
      factor w Q y * (1 + ‖y‖ ^ 2) ^ (-(((m : ℝ) + 1 + p) / 2)) * (u y) ^ (p - 1)) := by
  intro u
  have hu_conv : ConvexOn ℝ Set.univ u := convexOn_gnomonicSupportFn L Q
  have hu_cd1 : ContDiff ℝ 1 u := contDiff_one_gnomonicSupportFn hm hL hfL Q
  have hu_pos : ∀ y : E m, 0 < u y := gnomonicSupportFn_pos_of_hasOriginInInterior hL Q
  obtain ⟨L_g, hLg_pos, hu_lip⟩ := global_of_local hm hL hfL
    (local_gnomonic hm hL hw hs hfL hsol) Q
  let A : E m → ℝ := fun y => factor w Q y * (1 + ‖y‖ ^ 2) ^ (-(((m : ℝ) + 1 + p) / 2))
  let g : E m → ℝ := fun y => A y * (u y) ^ (p - 1)
  have hA_cd : ContDiff ℝ ∞ A :=
    (factor_smooth hs Q).mul (ContDiff.rpow_const_of_ne (contDiff_const.add (contDiff_norm_sq ℝ))
      fun y => (by positivity : (0 : ℝ) < 1 + ‖y‖ ^ 2).ne')
  have hg_pos : ∀ y ∈ (Set.univ : Set (E m)), 0 < g y := fun y _ =>
    mul_pos (mul_pos (factor_pos hw Q y) (Real.rpow_pos_of_pos (by positivity) _))
      (Real.rpow_pos_of_pos (hu_pos y) _)
  have hg_cd1 : ContDiff ℝ 1 g :=
    (hA_cd.of_le (by simp)).mul (hu_cd1.rpow_const_of_ne fun y => (hu_pos y).ne')
  have hg_locLip : ∀ x ∈ (Set.univ : Set (E m)), ∃ r > 0, Metric.closedBall x r ⊆ Set.univ ∧
      ∃ Kf : ℝ≥0, LipschitzOnWith Kf g (Metric.closedBall x r) := fun x _ => by
    obtain ⟨M, hM⟩ := (isCompact_closedBall x 1).exists_bound_of_continuousOn
      (hg_cd1.continuous_fderiv one_ne_zero).continuousOn
    refine ⟨1, one_pos, subset_univ _, (max 0 M).toNNReal,
      (convex_closedBall x 1).lipschitzOnWith_of_nnNorm_fderiv_le (𝕜 := ℝ)
        (fun y _ => hg_cd1.differentiable one_ne_zero y) fun y hy => ?_⟩
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (le_max_left _ _)]
    exact (hM y hy).trans (le_max_right _ _)
  have hMA : TauCeti.mongeAmpereMeasure (volume : Measure (E m)) (fun y => (u y : EReal)) =
      (volume : Measure (E m)).withDensity (fun y => ENNReal.ofReal (g y)) := by
    simpa [u, g, A] using mongeAmpere_weighted hm hL hfL hsol Q
  obtain ⟨α, hα0, hα1, hu_cd2, hu_hol, hpd, hdet⟩ :=
    PaperLib.MongeAmpere.contDiffOn_two_holder_of_c11_mongeAmpere hm isOpen_univ hLg_pos
      hu_conv hu_cd1 hu_lip hg_pos hg_locLip hMA
  have hu_cd_inf : ContDiffOn ℝ ∞ u Set.univ :=
    contDiffOn_infty_of_mongeAmpere_rpow hm hα0 hα1 isOpen_univ hu_cd2 hu_hol
      (fun y _ => hu_pos y) hpd hA_cd hdet
  exact ⟨contDiffOn_univ.mp hu_cd_inf, fun y => hpd y (mem_univ y), fun y => hdet y (mem_univ y)⟩

theorem weighted_regular {n : ℕ} (hn2 : 2 ≤ n)
    {L : ConvexBody (E n)} (hL : HasOriginInInterior L)
    {f_L : PosContSphere n} {p : ℝ} {w : E n → ℝ}
    (hw : ∀ v : Sphere n, 0 < w v.1)
    (hs : ∀ v : Sphere n, ContDiffAt ℝ ∞ w v.1)
    (hfL : (mixedVolumeContext hn2).HasCurvatureFn L f_L)
    (hsol : ∀ u : Sphere n, f_L u = w u.1 * (supportOnSphere L u) ^ (p - 1)) :
    L.IsSmoothStrictlyConvex ∧
    ∀ x : Sphere n, L.gaussCurvature x = (w x.1)⁻¹ * (L.innerSupportFun x.1) ^ (1 - p) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  exact patch_of_charts hL (smooth_gnomonic hm hL hw hs hfL hsol)

end UnifiedFlow.WeakRegularity
