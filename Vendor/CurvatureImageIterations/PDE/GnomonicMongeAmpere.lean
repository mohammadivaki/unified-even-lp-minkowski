module

public import CurvatureImageIterations.ConvexGeometry.MixedVolumeBridge
public import CurvatureImageIterations.ConvexGeometry.BusemannAndDivergence
public import PaperLib.Geometry.Convex.MixedVolume.SmoothSupport
public import PaperLib.Geometry.Convex.MixedVolume.MixedAreaMeasure
public import UnifiedFlow.Vendor.PaperLib.Geometry.Convex.CentroaffineSupport.PolarDuality
public import ExtraTauCeti.Analysis.Convex.MongeAmpere.Basic
public import ExtraTauCeti.Analysis.Convex.MongeAmpere.Convergence

import all PaperLib.Geometry.Convex.MixedVolume.CauchyProjection

@[expose] public section

/-!
# Gnomonic Support Functions and the Aleksandrov Monge–Ampère Equation

For a convex body `L ⊂ ℝ^{m+1}` (`1 ≤ m`) and an orthogonal map `Q : E (m + 1) ≃ₗᵢ[ℝ] E (m + 1)`,
the **gnomonic support function** on `E m = ℝ^m` is
$$u_{L, Q}(y) = h_L\bigl(Q(y, 1)\bigr).$$
This module proves unconditionally:
1. **Gnomonic spherical change of variables** (`setLIntegral_gnomonicSphere_eq` and
   `integral_gnomonicSphere_eq`): integrating on the open upper hemisphere `H⁺ ⊂ 𝕊^m` pulls back
   under `y ↦ (y, 1) / √(1 + ‖y‖²)` with Jacobian `(1 + ‖y‖²)^{-(m+1)/2}`.
2. **Smooth Hessian determinant formula** (`det_fderiv_grad_gnomonicSupportFn_of_isC2Plus`):
   for `M.IsC2Plus`,
   `det (D² u_{M, Q}(y)) = (1 + ‖y‖²)^{-(m+2)/2} * (M.gaussCurvature (Q (gnomonicSphere y)))⁻¹`.
3. **Aleksandrov Monge–Ampère identity** (`mongeAmpereMeasure_gnomonicSupportFn_eq`):
   approximating a general convex body `L` by `C²_+` bodies (`ConvexBody.exists_isC2Plus_dist_lt`)
   and passing to the vague limit via `TauCeti.Analysis.Convex.MongeAmpere.Convergence` and
   `tendsto_integral_areaMeasure`, if `L` has curvature function `f_L`, then
   `MA_{u_{L, Q}} = (1 + ‖y‖²)^{-(m+2)/2} * f_L(Q (gnomonicSphere y)) dy`.
4. **`L_p` Minkowski specialization** (`mongeAmpereMeasure_gnomonicSupportFn_lp`):
   if `h_L^{1-p} f_L = c > 0`, then
   `MA_{u_{L, Q}} = c * (1 + ‖y‖²)^{-(m+1+p)/2} * u_{L, Q}(y)^{p-1} dy`.
-/

open scoped RealInnerProductSpace Pointwise Topology ENNReal NNReal ContDiff Gradient
open Set Metric Filter MeasureTheory

namespace CurvatureImageIterations

noncomputable section

/-! ### Gnomonic lift, projection, and hemisphere homeomorphism -/

/-- Orthogonal linear isometric embedding `y ↦ (y, 0)` from `E m` into `E (m + 1)`. -/
def gnomonicEmbed (m : ℕ) : E m →ₗᵢ[ℝ] E (m + 1) where
  toLinearMap :=
    { toFun := fun y => WithLp.toLp 2 (Fin.snoc (WithLp.ofLp y) (0 : ℝ))
      map_add' := fun x y => by
        ext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
      map_smul' := fun c x => by
        ext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp }
  norm_map' := fun y => by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_castSucc]
    simp

/-- North pole `e_{m+1} = (0, …, 0, 1) ∈ E (m + 1)`. -/
def northPoleVec (m : ℕ) : E (m + 1) :=
  EuclideanSpace.single (Fin.last m) (1 : ℝ)

/-- Affine gnomonic lift `y ↦ (y, 1) ∈ E (m + 1)`. -/
def gnomonicLift {m : ℕ} (y : E m) : E (m + 1) :=
  gnomonicEmbed m y + northPoleVec m

/-- Orthogonal projection `(x', x_{m+1}) ↦ x'` from `E (m + 1)` to `E m`. -/
def gnomonicProj (m : ℕ) : E (m + 1) →ₗ[ℝ] E m where
  toFun x := WithLp.toLp 2 (Fin.init (WithLp.ofLp x))
  map_add' x y := by ext j; simp [Fin.init]
  map_smul' c x := by ext j; simp [Fin.init]

@[simp] lemma gnomonicEmbed_apply_castSucc {m : ℕ} (y : E m) (j : Fin m) :
    gnomonicEmbed m y j.castSucc = y j := by
  change (Fin.snoc (α := fun _ : Fin (m + 1) => ℝ) (WithLp.ofLp y) (0 : ℝ)) j.castSucc = y j
  simp

@[simp] lemma gnomonicEmbed_apply_last {m : ℕ} (y : E m) :
    gnomonicEmbed m y (Fin.last m) = 0 := by
  change (Fin.snoc (α := fun _ : Fin (m + 1) => ℝ) (WithLp.ofLp y) (0 : ℝ)) (Fin.last m) = 0
  simp

@[simp] lemma northPoleVec_apply_castSucc {m : ℕ} (j : Fin m) :
    northPoleVec m j.castSucc = 0 := by
  simp [northPoleVec, Fin.castSucc_ne_last]

@[simp] lemma northPoleVec_apply_last {m : ℕ} :
    northPoleVec m (Fin.last m) = 1 := by
  simp [northPoleVec]

@[simp] lemma norm_northPoleVec (m : ℕ) : ‖northPoleVec m‖ = 1 := by
  simp [northPoleVec]

@[simp] lemma inner_gnomonicEmbed_northPoleVec {m : ℕ} (y : E m) :
    ⟪gnomonicEmbed m y, northPoleVec m⟫ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_castSucc]
  simp

@[simp] lemma gnomonicLift_apply_castSucc {m : ℕ} (y : E m) (j : Fin m) :
    gnomonicLift y j.castSucc = y j := by
  simp [gnomonicLift]

@[simp] lemma gnomonicLift_apply_last {m : ℕ} (y : E m) :
    gnomonicLift y (Fin.last m) = 1 := by
  simp [gnomonicLift]

lemma norm_sq_gnomonicLift {m : ℕ} (y : E m) :
    ‖gnomonicLift y‖ ^ 2 = 1 + ‖y‖ ^ 2 := by
  rw [gnomonicLift, norm_add_sq_real, inner_gnomonicEmbed_northPoleVec,
    (gnomonicEmbed m).norm_map, norm_northPoleVec]
  ring

lemma norm_gnomonicLift {m : ℕ} (y : E m) :
    ‖gnomonicLift y‖ = Real.sqrt (1 + ‖y‖ ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg (gnomonicLift y)), norm_sq_gnomonicLift]

lemma norm_gnomonicLift_pos {m : ℕ} (y : E m) : 0 < ‖gnomonicLift y‖ := by
  rw [norm_gnomonicLift]; exact Real.sqrt_pos.mpr (by positivity)

lemma gnomonicLift_ne_zero {m : ℕ} (y : E m) : gnomonicLift y ≠ 0 :=
  norm_pos_iff.mp (norm_gnomonicLift_pos y)

lemma contDiff_gnomonicLift (m : ℕ) : ContDiff ℝ ∞ (gnomonicLift (m := m)) :=
  (gnomonicEmbed m).toContinuousLinearMap.contDiff.add contDiff_const

lemma hasFDerivAt_gnomonicLift {m : ℕ} (y : E m) :
    HasFDerivAt (gnomonicLift (m := m)) (gnomonicEmbed m).toContinuousLinearMap y := by
  have h := ((gnomonicEmbed m).toContinuousLinearMap.hasFDerivAt (x := y)).add
    (hasFDerivAt_const (northPoleVec m) y)
  simpa only [add_zero] using (show HasFDerivAt (gnomonicLift (m := m))
    ((gnomonicEmbed m).toContinuousLinearMap + 0) y from h)

lemma fderiv_gnomonicLift {m : ℕ} (y : E m) :
    fderiv ℝ (gnomonicLift (m := m)) y = (gnomonicEmbed m).toContinuousLinearMap :=
  (hasFDerivAt_gnomonicLift y).fderiv

@[simp] lemma gnomonicProj_gnomonicEmbed {m : ℕ} (y : E m) :
    gnomonicProj m (gnomonicEmbed m y) = y := by
  ext j; change Fin.init (WithLp.ofLp (gnomonicEmbed m y)) j = y j
  simp [Fin.init]

@[simp] lemma inner_gnomonicEmbed_left {m : ℕ} (v : E m) (x : E (m + 1)) :
    ⟪gnomonicEmbed m v, x⟫ = ⟪v, gnomonicProj m x⟫ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_castSucc]
  simp [gnomonicProj, Fin.init]

@[simp] lemma inner_gnomonicEmbed_right {m : ℕ} (x : E (m + 1)) (v : E m) :
    ⟪x, gnomonicEmbed m v⟫ = ⟪gnomonicProj m x, v⟫ := by
  rw [real_inner_comm, inner_gnomonicEmbed_left, real_inner_comm]

/-- Open upper hemisphere `H⁺ = {u ∈ 𝕊^m | u_{m+1} > 0}`. -/
def upperHemisphere (m : ℕ) : Set (Sphere (m + 1)) :=
  {u : Sphere (m + 1) | 0 < u.1 (Fin.last m)}

lemma isOpen_upperHemisphere (m : ℕ) : IsOpen (upperHemisphere m) :=
  isOpen_lt continuous_const ((PiLp.continuous_apply 2 _ (Fin.last m)).comp continuous_subtypeVal)

/-- Gnomonic projection `y ↦ (y, 1) / √(1 + ‖y‖²)` from `E m` into `𝕊^m`. -/
def gnomonicSphere {m : ℕ} (y : E m) : Sphere (m + 1) :=
  ⟨‖gnomonicLift y‖⁻¹ • gnomonicLift y, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_gnomonicLift_pos y).ne']⟩

lemma gnomonicSphere_mem_upperHemisphere {m : ℕ} (y : E m) :
    gnomonicSphere y ∈ upperHemisphere m := by
  change 0 < (‖gnomonicLift y‖⁻¹ • gnomonicLift y) (Fin.last m)
  rw [PiLp.smul_apply, smul_eq_mul, gnomonicLift_apply_last, mul_one]
  exact inv_pos.mpr (norm_gnomonicLift_pos y)

lemma gnomonicSphere_apply_last {m : ℕ} (y : E m) :
    (gnomonicSphere y).1 (Fin.last m) = (Real.sqrt (1 + ‖y‖ ^ 2))⁻¹ := by
  change (‖gnomonicLift y‖⁻¹ • gnomonicLift y) (Fin.last m) = _
  rw [PiLp.smul_apply, smul_eq_mul, gnomonicLift_apply_last, mul_one, norm_gnomonicLift]

lemma continuous_gnomonicSphere (m : ℕ) : Continuous (gnomonicSphere (m := m)) := by
  refine Continuous.subtype_mk ?_ _
  exact (((contDiff_gnomonicLift m).continuous.norm.inv₀ fun y =>
    (norm_gnomonicLift_pos y).ne').smul (contDiff_gnomonicLift m).continuous)

/-- Inverse of `gnomonicSphere` on `H⁺`: `u ↦ (u_{m+1})⁻¹ • proj(u)`. -/
def gnomonicSphereInv {m : ℕ} (u : Sphere (m + 1)) : E m :=
  (u.1 (Fin.last m))⁻¹ • gnomonicProj m u.1

lemma continuousOn_gnomonicSphereInv (m : ℕ) :
    ContinuousOn (gnomonicSphereInv (m := m)) (upperHemisphere m) := by
  have h1 : ContinuousOn (fun u : Sphere (m + 1) => (u.1 (Fin.last m))⁻¹) (upperHemisphere m) :=
    (((PiLp.continuous_apply 2 _ (Fin.last m)).comp continuous_subtypeVal).continuousOn.inv₀
      fun u hu => ne_of_gt hu)
  have h2 : ContinuousOn (fun u : Sphere (m + 1) => gnomonicProj m u.1) (upperHemisphere m) :=
    ((gnomonicProj m).continuous_of_finiteDimensional.comp continuous_subtypeVal).continuousOn
  exact h1.smul h2

lemma gnomonicSphereInv_gnomonicSphere {m : ℕ} (y : E m) :
    gnomonicSphereInv (gnomonicSphere y) = y := by
  ext j
  change ((‖gnomonicLift y‖⁻¹ • gnomonicLift y) (Fin.last m))⁻¹ *
    ((‖gnomonicLift y‖⁻¹ • gnomonicLift y) j.castSucc) = y j
  simp only [PiLp.smul_apply, smul_eq_mul, gnomonicLift_apply_last, gnomonicLift_apply_castSucc,
    mul_one, inv_inv]
  rw [← mul_assoc, mul_inv_cancel₀ (norm_gnomonicLift_pos y).ne', one_mul]

lemma gnomonicSphere_gnomonicSphereInv {m : ℕ} {u : Sphere (m + 1)} (hu : u ∈ upperHemisphere m) :
    gnomonicSphere (gnomonicSphereInv u) = u := by
  have hlast : 0 < u.1 (Fin.last m) := hu
  have hlift : gnomonicLift (gnomonicSphereInv u) = (u.1 (Fin.last m))⁻¹ • u.1 := by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [PiLp.smul_apply, inv_mul_cancel₀ hlast.ne']
    · simp [gnomonicSphereInv, gnomonicProj, Fin.init, PiLp.smul_apply]
  have hnorm : ‖gnomonicLift (gnomonicSphereInv u)‖ = (u.1 (Fin.last m))⁻¹ := by
    rw [hlift, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hlast.le),
      mem_sphere_zero_iff_norm.mp u.2, mul_one]
  apply Subtype.ext
  change ‖gnomonicLift (gnomonicSphereInv u)‖⁻¹ • gnomonicLift (gnomonicSphereInv u) = u.1
  rw [hnorm, inv_inv, hlift, smul_smul, mul_inv_cancel₀ hlast.ne', one_smul]

lemma gnomonicSphere_injective (m : ℕ) : Function.Injective (gnomonicSphere (m := m)) :=
  Function.LeftInverse.injective gnomonicSphereInv_gnomonicSphere

lemma range_gnomonicSphere (m : ℕ) : Set.range (gnomonicSphere (m := m)) = upperHemisphere m := by
  ext u
  exact ⟨by rintro ⟨y, rfl⟩; exact gnomonicSphere_mem_upperHemisphere y,
    fun hu => ⟨gnomonicSphereInv u, gnomonicSphere_gnomonicSphereInv hu⟩⟩

lemma isOpenEmbedding_gnomonicSphere (m : ℕ) :
    Topology.IsOpenEmbedding (gnomonicSphere (m := m)) := by
  refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_gnomonicSphere m) (gnomonicSphere_injective m) ?_
  intro U hU
  have heq : gnomonicSphere '' U = upperHemisphere m ∩ gnomonicSphereInv ⁻¹' U := by
    ext u; simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨gnomonicSphere_mem_upperHemisphere y, by rwa [gnomonicSphereInv_gnomonicSphere]⟩
    · rintro ⟨hu, hy⟩
      exact ⟨gnomonicSphereInv u, hy, gnomonicSphere_gnomonicSphereInv hu⟩
  rw [heq]
  exact (continuousOn_gnomonicSphereInv m).isOpen_inter_preimage (isOpen_upperHemisphere m) hU

lemma measurableEmbedding_gnomonicSphere (m : ℕ) :
    MeasurableEmbedding (gnomonicSphere (m := m)) :=
  (isOpenEmbedding_gnomonicSphere m).measurableEmbedding

/-- The gnomonic support function `u_{L, Q}(y) = h_L(Q(y, 1))` on `E m`. -/
def gnomonicSupportFn {m : ℕ} (L : ConvexBody (E (m + 1)))
    (Q : E (m + 1) ≃ₗᵢ[ℝ] E (m + 1)) (y : E m) : ℝ :=
  supportFn L (Q (gnomonicLift y))

lemma gnomonicSupportFn_eq_linearImage {m : ℕ} (L : ConvexBody (E (m + 1)))
    (Q : E (m + 1) ≃ₗᵢ[ℝ] E (m + 1)) (y : E m) :
    gnomonicSupportFn L Q y =
      gnomonicSupportFn (linearImage (Q.symm : E (m + 1) →ₗ[ℝ] E (m + 1)) L)
        (LinearIsometryEquiv.refl ℝ (E (m + 1))) y := by
  rw [gnomonicSupportFn, gnomonicSupportFn, LinearIsometryEquiv.coe_refl, id_eq, supportFn, supportFn]
  congr 1; ext t
  simp only [Set.mem_image, coe_linearImage]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨Q.symm x, ⟨x, hx, rfl⟩, ?_⟩
    simpa [LinearIsometryEquiv.apply_symm_apply] using Q.symm.inner_map_map x (Q (gnomonicLift y))
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨x, hx, ?_⟩
    simpa [LinearIsometryEquiv.apply_symm_apply] using (Q.symm.inner_map_map x (Q (gnomonicLift y))).symm

lemma gnomonicSupportFn_eq_mul_supportOnSphere {m : ℕ} (L : ConvexBody (E (m + 1)))
    (Q : E (m + 1) ≃ₗᵢ[ℝ] E (m + 1)) (y : E m) :
    gnomonicSupportFn L Q y =
      Real.sqrt (1 + ‖y‖ ^ 2) *
        supportOnSphere L (sphereHomeomorphOfLinearIsometryEquiv Q (gnomonicSphere y)) := by
  have hpos := norm_gnomonicLift_pos y
  have hvec : Q (gnomonicLift y) =
      ‖gnomonicLift y‖ • (sphereHomeomorphOfLinearIsometryEquiv Q (gnomonicSphere y)).1 := by
    change Q (gnomonicLift y) = ‖gnomonicLift y‖ • Q (‖gnomonicLift y‖⁻¹ • gnomonicLift y)
    rw [map_smul, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  rw [gnomonicSupportFn, hvec, supportFn_smul_vec L hpos.le, norm_gnomonicLift]
  rfl

lemma convexOn_gnomonicSupportFn {m : ℕ} (L : ConvexBody (E (m + 1)))
    (Q : E (m + 1) ≃ₗᵢ[ℝ] E (m + 1)) :
    ConvexOn ℝ Set.univ (gnomonicSupportFn L Q) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have hlin : Q (gnomonicLift (a • x + b • y)) = a • Q (gnomonicLift x) + b • Q (gnomonicLift y) := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    simp only [gnomonicLift, map_add, map_smul, smul_add]
    have h1 : a • northPoleVec m + b • northPoleVec m = northPoleVec m := by
      rw [← add_smul, hab, one_smul]
    rw [add_add_add_comm, h1]
  rw [gnomonicSupportFn, hlin]
  calc supportFn L (a • Q (gnomonicLift x) + b • Q (gnomonicLift y))
      ≤ supportFn L (a • Q (gnomonicLift x)) + supportFn L (b • Q (gnomonicLift y)) :=
        supportFn_add_vec L _ _
    _ = a * gnomonicSupportFn L Q x + b * gnomonicSupportFn L Q y := by
        rw [supportFn_smul_vec L ha, supportFn_smul_vec L hb]; rfl

lemma continuous_gnomonicSupportFn {m : ℕ} (L : ConvexBody (E (m + 1)))
    (Q : E (m + 1) ≃ₗᵢ[ℝ] E (m + 1)) :
    Continuous (gnomonicSupportFn L Q) :=
  continuousOn_univ.mp <| by
    simpa [interior_univ] using (convexOn_gnomonicSupportFn L Q).continuousOn_interior

lemma lipschitz_gnomonicSupportFn {m : ℕ} (L : ConvexBody (E (m + 1)))
    (Q : E (m + 1) ≃ₗᵢ[ℝ] E (m + 1)) :
    ∃ R : ℝ≥0, LipschitzWith R (gnomonicSupportFn L Q) := by
  obtain ⟨R, hR_pos, hR⟩ := L.isBounded.exists_pos_norm_le
  refine ⟨⟨R, hR_pos.le⟩, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  rw [Real.dist_eq, abs_le]
  have hhalf : ∀ a b : E m, gnomonicSupportFn L Q a - gnomonicSupportFn L Q b ≤ R * dist a b := by
    intro a b
    obtain ⟨p, hp, hpeq⟩ := exists_mem_supportFn_eq L (Q (gnomonicLift a))
    have h2 : ⟪p, Q (gnomonicLift b)⟫ ≤ gnomonicSupportFn L Q b := inner_le_supportFn hp _
    have hsub : Q (gnomonicLift a) - Q (gnomonicLift b) = Q (gnomonicEmbed m (a - b)) := by
      rw [← map_sub]; congr 1
      simp only [gnomonicLift, add_sub_add_right_eq_sub, map_sub]
    calc gnomonicSupportFn L Q a - gnomonicSupportFn L Q b
        ≤ ⟪p, Q (gnomonicLift a)⟫ - ⟪p, Q (gnomonicLift b)⟫ := by
          change supportFn L (Q (gnomonicLift a)) - gnomonicSupportFn L Q b ≤ _
          linarith
      _ = ⟪p, Q (gnomonicLift a) - Q (gnomonicLift b)⟫ := (inner_sub_right _ _ _).symm
      _ = ⟪p, Q (gnomonicEmbed m (a - b))⟫ := by rw [hsub]
      _ ≤ ‖p‖ * ‖Q (gnomonicEmbed m (a - b))‖ := real_inner_le_norm _ _
      _ = ‖p‖ * dist a b := by rw [Q.norm_map, (gnomonicEmbed m).norm_map, dist_eq_norm]
      _ ≤ R * dist a b := mul_le_mul_of_nonneg_right (hR p hp) dist_nonneg
  change -(R * dist x y) ≤ _ ∧ _ ≤ R * dist x y
  exact ⟨by have := hhalf y x; rw [dist_comm] at this; linarith, hhalf x y⟩

lemma gnomonicSupportFn_pos_of_hasOriginInInterior {m : ℕ} {L : ConvexBody (E (m + 1))}
    (hL : HasOriginInInterior L) (Q : E (m + 1) ≃ₗᵢ[ℝ] E (m + 1)) (y : E m) :
    0 < gnomonicSupportFn L Q y := by
  rw [gnomonicSupportFn_eq_mul_supportOnSphere]
  exact mul_pos (Real.sqrt_pos.mpr (by positivity))
    (supportOnSphere_pos_of_hasOriginInInterior hL _)

/-! ### Gnomonic spherical change of variables (via Fubini + polar coordinates on a cone) -/

/-- The coordinate splitting `E (m + 1) ≃ᵐ ℝ × E m` extracting the last coordinate `Fin.last m`
and the first `m` coordinates `Fin.init`, which preserves Lebesgue volume. -/
private def splitLastEquiv (m : ℕ) : E (m + 1) ≃ᵐ ℝ × E m :=
  (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)).symm.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) (Fin.last m)).trans
      ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin m → ℝ))))

private lemma volume_preserving_splitLastEquiv (m : ℕ) :
    MeasurePreserving (splitLastEquiv m) (volume : Measure (E (m + 1)))
      ((volume : Measure ℝ).prod (volume : Measure (E m))) := by
  have h1 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)).symm
      (volume : Measure (E (m + 1))) (volume : Measure (Fin (m + 1) → ℝ)) :=
    (PiLp.volume_preserving_toLp (Fin (m + 1))).symm
  have h2 : MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) (Fin.last m))
      (volume : Measure (Fin (m + 1) → ℝ))
      ((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ))) :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) (Fin.last m)
  have h3 : MeasurePreserving
      ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin m → ℝ)))
      ((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ)))
      ((volume : Measure ℝ).prod (volume : Measure (E m))) :=
    (MeasurePreserving.id (volume : Measure ℝ)).prod (PiLp.volume_preserving_toLp (Fin m))
  exact h3.comp (h2.comp h1)

private lemma splitLastEquiv_apply {m : ℕ} (z : E (m + 1)) :
    splitLastEquiv m z = (z (Fin.last m), gnomonicProj m z) := by
  apply Prod.ext
  · rfl
  · ext j
    change (Fin.removeNth (Fin.last m) (WithLp.ofLp z)) j = z j.castSucc
    simp [Fin.removeNth, Fin.succAbove_last]

/-- Exact measure identity for `gnomonicSphere`: for every measurable set `s ⊆ E m`,
`∫⁻ u in gnomonicSphere '' s, ENNReal.ofReal ((u_{m+1})^{-(m+1)}) ∂σ = volume s`. -/
theorem lintegral_inv_last_pow_gnomonicSphere {m : ℕ} {s : Set (E m)} (hs : MeasurableSet s) :
    ∫⁻ u in gnomonicSphere '' s,
        ENNReal.ofReal ((u.1 (Fin.last m)) ^ (-(m + 1 : ℝ))) ∂(sphereMeasure (m + 1)) =
      (volume : Measure (E m)) s := by
  let C : Set (E (m + 1)) :=
    {z | 0 < z (Fin.last m) ∧ z (Fin.last m) < 1 ∧ (z (Fin.last m))⁻¹ • gnomonicProj m z ∈ s}
  have hC_pre : C = splitLastEquiv m ⁻¹' {p : ℝ × E m | p.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ p.1⁻¹ • p.2 ∈ s} := by
    ext z; simp [C, splitLastEquiv_apply, Set.mem_Ioo, and_assoc]
  have hC'_meas : MeasurableSet {p : ℝ × E m | p.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ p.1⁻¹ • p.2 ∈ s} :=
    (measurableSet_Ioo.preimage measurable_fst).inter
      (hs.preimage ((measurable_fst.inv).smul measurable_snd))
  -- Way 1: Cartesian Fubini gives `volume C = (m + 1)⁻¹ * volume s`.
  have hvol_cart : (volume : Measure (E (m + 1))) C =
      ENNReal.ofReal ((m + 1 : ℝ)⁻¹) * (volume : Measure (E m)) s := by
    rw [hC_pre, (volume_preserving_splitLastEquiv m).measure_preimage hC'_meas.nullMeasurableSet,
      Measure.prod_apply hC'_meas]
    have hsec : ∀ t : ℝ,
        (volume : Measure (E m)) (Prod.mk t ⁻¹' {p : ℝ × E m | p.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ p.1⁻¹ • p.2 ∈ s}) =
        Set.indicator (Set.Ioo (0 : ℝ) 1) (fun t => ENNReal.ofReal (t ^ m) * (volume : Measure (E m)) s) t := by
      intro t
      by_cases ht : t ∈ Set.Ioo (0 : ℝ) 1
      · rw [Set.indicator_of_mem ht]
        have heq : Prod.mk t ⁻¹' {p : ℝ × E m | p.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ p.1⁻¹ • p.2 ∈ s} = t • s := by
          ext x
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, ht, true_and,
            Set.mem_smul_set_iff_inv_smul_mem₀ ht.1.ne']
        rw [heq, Measure.addHaar_smul, finrank_euclideanSpace_fin, abs_of_nonneg (pow_nonneg ht.1.le m)]
      · rw [Set.indicator_of_notMem ht]
        have heq : Prod.mk t ⁻¹' {p : ℝ × E m | p.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ p.1⁻¹ • p.2 ∈ s} = ∅ := by
          ext x
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          exact fun h => ht h.1
        rw [heq, measure_empty]
    simp_rw [hsec]
    rw [lintegral_indicator measurableSet_Ioo]
    have hm_pow : Measurable (fun a : ℝ => ENNReal.ofReal (a ^ m)) :=
      ENNReal.measurable_ofReal.comp (measurable_id.pow_const m)
    rw [lintegral_mul_const _ hm_pow]
    congr 1
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
        ((continuous_pow m).intervalIntegrable 0 1))
      (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht => pow_nonneg ht.1.le m),
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one,
      integral_pow]
    simp [div_eq_inv_mul]
  -- Way 2: Polar coordinates via `homeomorphUnitSphereProd`.
  let e := homeomorphUnitSphereProd (E (m + 1))
  let S : Set (Sphere (m + 1) × Set.Ioi (0 : ℝ)) :=
    {p | p.1 ∈ gnomonicSphere '' s ∧ p.2.1 < (p.1.1 (Fin.last m))⁻¹}
  have himg_meas : MeasurableSet (gnomonicSphere '' s) :=
    (measurableEmbedding_gnomonicSphere m).measurableSet_image.mpr hs
  have hS_meas : MeasurableSet S := by
    have hS_eq : S = (Prod.fst ⁻¹' (gnomonicSphere '' s)) ∩
        {p : Sphere (m + 1) × Set.Ioi (0 : ℝ) | p.2.1 < (p.1.1 (Fin.last m))⁻¹} := rfl
    rw [hS_eq]
    refine (himg_meas.preimage measurable_fst).inter ?_
    exact measurableSet_lt (continuous_subtypeVal.comp continuous_snd).measurable
      ((((PiLp.continuous_apply 2 _ (Fin.last m)).comp continuous_subtypeVal).comp
        continuous_fst).measurable.inv)
  have hpre : (Subtype.val : ({(0 : E (m + 1))}ᶜ : Set (E (m + 1))) → E (m + 1)) ⁻¹' C = e ⁻¹' S := by
    ext ⟨z, hz⟩
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, C, S, e]
    have hz0 : z ≠ 0 := by simpa using hz
    have hznorm : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    set u : Sphere (m + 1) := (homeomorphUnitSphereProd (E (m + 1)) ⟨z, hz⟩).1
    have hu_val : u.1 = ‖z‖⁻¹ • z :=
      homeomorphUnitSphereProd_apply_fst_coe (E (m + 1)) ⟨z, hz⟩
    have hsnd : (homeomorphUnitSphereProd (E (m + 1)) ⟨z, hz⟩).2.1 = ‖z‖ :=
      homeomorphUnitSphereProd_apply_snd_coe (E (m + 1)) ⟨z, hz⟩
    have hzlast_eq : u.1 (Fin.last m) = ‖z‖⁻¹ * z (Fin.last m) := by
      rw [hu_val, PiLp.smul_apply, smul_eq_mul]
    rw [hsnd]
    constructor
    · rintro ⟨hpos, hlt1, hmem⟩
      have hu_last_pos : 0 < u.1 (Fin.last m) := by rw [hzlast_eq]; positivity
      have hinv_eq : gnomonicSphereInv u = (z (Fin.last m))⁻¹ • gnomonicProj m z := by
        ext j
        change (u.1 (Fin.last m))⁻¹ * (u.1 j.castSucc) = (z (Fin.last m))⁻¹ * (z j.castSucc)
        rw [hzlast_eq, show u.1 j.castSucc = ‖z‖⁻¹ * z j.castSucc by
          rw [hu_val, PiLp.smul_apply, smul_eq_mul]]
        field_simp [hznorm.ne', hpos.ne']
      refine ⟨⟨gnomonicSphereInv u, hinv_eq ▸ hmem, gnomonicSphere_gnomonicSphereInv hu_last_pos⟩, ?_⟩
      rw [hzlast_eq, mul_inv, inv_inv]
      exact (lt_mul_inv_iff₀ hpos).mpr (by simpa [mul_comm] using mul_lt_mul_of_pos_left hlt1 hznorm)
    · rintro ⟨⟨y, hy, huy⟩, hlt⟩
      have hu_last_pos : 0 < u.1 (Fin.last m) := huy ▸ gnomonicSphere_mem_upperHemisphere y
      have hpos : 0 < z (Fin.last m) := by
        have h1 : 0 < ‖z‖⁻¹ * z (Fin.last m) := hzlast_eq ▸ hu_last_pos
        exact pos_of_mul_pos_right h1 (inv_nonneg.mpr hznorm.le)
      have hlt1 : z (Fin.last m) < 1 := by
        rw [hzlast_eq, mul_inv, inv_inv] at hlt
        have h1 := (lt_mul_inv_iff₀ hpos).mp hlt
        exact lt_of_mul_lt_mul_left (by simpa [mul_comm] using h1) hznorm.le
      have hinv_eq : (z (Fin.last m))⁻¹ • gnomonicProj m z = y := by
        have h2 : gnomonicSphereInv u = y := by rw [← huy, gnomonicSphereInv_gnomonicSphere]
        rw [← h2]; ext j
        change (z (Fin.last m))⁻¹ * (z j.castSucc) = (u.1 (Fin.last m))⁻¹ * (u.1 j.castSucc)
        rw [hzlast_eq, show u.1 j.castSucc = ‖z‖⁻¹ * z j.castSucc by
          rw [hu_val, PiLp.smul_apply, smul_eq_mul]]
        field_simp [hznorm.ne', hpos.ne']
      exact ⟨hpos, hlt1, hinv_eq ▸ hy⟩
  have hvol_pol : (volume : Measure (E (m + 1))) C =
      ((sphereMeasure (m + 1)).prod (Measure.volumeIoiPow m)) S := by
    have hmp := Measure.measurePreserving_homeomorphUnitSphereProd (volume : Measure (E (m + 1)))
    rw [finrank_euclideanSpace_fin, Nat.add_sub_cancel] at hmp
    have h1 := hmp.measure_preimage hS_meas.nullMeasurableSet
    rw [← hpre, comap_subtypeVal_apply (measurableSet_singleton (0 : E (m + 1))).compl] at h1
    have h2 : Subtype.val '' ((Subtype.val : ({(0 : E (m + 1))}ᶜ : Set (E (m + 1))) → E (m + 1)) ⁻¹' C) = C \ {0} := by
      ext z; simp [and_comm]
    rw [h2, measure_sdiff_null (measure_singleton (0 : E (m + 1)))] at h1
    exact h1
  have hprod : ((sphereMeasure (m + 1)).prod (Measure.volumeIoiPow m)) S =
      ENNReal.ofReal ((m + 1 : ℝ)⁻¹) *
        ∫⁻ u in gnomonicSphere '' s, ENNReal.ofReal ((u.1 (Fin.last m)) ^ (-(m + 1 : ℝ)))
          ∂(sphereMeasure (m + 1)) := by
    rw [Measure.prod_apply hS_meas, ← lintegral_indicator himg_meas, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun u => ?_
    by_cases hu : u ∈ gnomonicSphere '' s
    · rw [Set.indicator_of_mem hu]
      obtain ⟨y, _, rfl⟩ := hu
      have hlast_pos : 0 < (gnomonicSphere y).1 (Fin.last m) := gnomonicSphere_mem_upperHemisphere y
      let r : Set.Ioi (0 : ℝ) := ⟨((gnomonicSphere y).1 (Fin.last m))⁻¹, inv_pos.mpr hlast_pos⟩
      have hsec' : Prod.mk (gnomonicSphere y) ⁻¹' S = Set.Iio r := by
        ext t; simp only [Set.mem_preimage, Set.mem_ofPred_eq, S, Set.mem_Iio, r]
        exact ⟨fun h => h.2, fun h => ⟨⟨y, ‹y ∈ s›, rfl⟩, h⟩⟩
      rw [hsec', Measure.volumeIoiPow_apply_Iio]
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      change (((gnomonicSphere y).1 (Fin.last m))⁻¹) ^ (m + 1) / ((m : ℝ) + 1) =
        ((m : ℝ) + 1)⁻¹ * ((gnomonicSphere y).1 (Fin.last m)) ^ (-(m + 1 : ℝ))
      rw [Real.rpow_neg hlast_pos.le, show (m + 1 : ℝ) = ((m + 1 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast, inv_pow, div_eq_inv_mul]
    · rw [Set.indicator_of_notMem hu, mul_zero]
      have hsec : Prod.mk u ⁻¹' S = ∅ := by
        ext t
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, S]
        exact fun h => hu h.1
      rw [hsec, measure_empty]
  have heq : ENNReal.ofReal ((m + 1 : ℝ)⁻¹) * (volume : Measure (E m)) s =
      ENNReal.ofReal ((m + 1 : ℝ)⁻¹) *
        ∫⁻ u in gnomonicSphere '' s, ENNReal.ofReal ((u.1 (Fin.last m)) ^ (-(m + 1 : ℝ)))
          ∂(sphereMeasure (m + 1)) := by
    rw [← hvol_cart, hvol_pol, hprod]
  have hpos : ENNReal.ofReal ((m + 1 : ℝ)⁻¹) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
  exact ((ENNReal.mul_right_inj hpos ENNReal.ofReal_ne_top).mp heq).symm

/-- Gnomonic pushforward of Lebesgue measure with weight `(1 + ‖y‖²)^{-(m+1)/2}` equals spherical
measure restricted to the open upper hemisphere `H⁺`. -/
theorem map_gnomonicSphere_withDensity (m : ℕ) :
    Measure.map (gnomonicSphere (m := m))
      ((volume : Measure (E m)).withDensity
        (fun y => ENNReal.ofReal ((1 + ‖y‖ ^ 2) ^ (-((m + 1 : ℝ) / 2))))) =
      (sphereMeasure (m + 1)).restrict (upperHemisphere m) := by
  have hvol_map : Measure.map (gnomonicSphere (m := m)) (volume : Measure (E m)) =
      ((sphereMeasure (m + 1)).restrict (upperHemisphere m)).withDensity
        (fun u => ENNReal.ofReal ((u.1 (Fin.last m)) ^ (-(m + 1 : ℝ)))) := by
    ext A hA
    rw [Measure.map_apply (continuous_gnomonicSphere m).measurable hA,
      withDensity_apply _ hA, Measure.restrict_restrict hA]
    set s : Set (E m) := gnomonicSphere ⁻¹' A
    have hs : MeasurableSet s := (continuous_gnomonicSphere m).measurable hA
    have himg : gnomonicSphere '' s = A ∩ upperHemisphere m := by
      rw [Set.image_preimage_eq_inter_range, range_gnomonicSphere]
    rw [← himg, lintegral_inv_last_pow_gnomonicSphere hs]
  have hw_meas : Measurable (fun y : E m => ENNReal.ofReal ((1 + ‖y‖ ^ 2) ^ (-((m + 1 : ℝ) / 2)))) :=
    ENNReal.measurable_ofReal.comp
      ((continuous_const.add (continuous_norm.pow 2)).rpow_const fun y =>
        Or.inl (by positivity : (0 : ℝ) < 1 + ‖y‖ ^ 2).ne').measurable
  have hu_meas : Measurable (fun u : Sphere (m + 1) => ENNReal.ofReal ((u.1 (Fin.last m)) ^ (m + 1 : ℝ))) :=
    ENNReal.measurable_ofReal.comp
      ((((PiLp.continuous_apply 2 _ (Fin.last m)).comp continuous_subtypeVal).measurable).pow_const _)
  have hu_inv_meas : Measurable (fun u : Sphere (m + 1) => ENNReal.ofReal ((u.1 (Fin.last m)) ^ (-(m + 1 : ℝ)))) :=
    ENNReal.measurable_ofReal.comp
      ((((PiLp.continuous_apply 2 _ (Fin.last m)).comp continuous_subtypeVal).measurable).pow_const _)
  ext A hA
  rw [Measure.map_apply (continuous_gnomonicSphere m).measurable hA,
    withDensity_apply _ ((continuous_gnomonicSphere m).measurable hA)]
  have hcomp : ∀ y : E m,
      ENNReal.ofReal ((1 + ‖y‖ ^ 2) ^ (-((m + 1 : ℝ) / 2))) =
      ENNReal.ofReal (((gnomonicSphere y).1 (Fin.last m)) ^ (m + 1 : ℝ)) := by
    intro y
    congr 1
    rw [gnomonicSphere_apply_last, Real.inv_rpow (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
      ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 1 + ‖y‖ ^ 2), ← Real.rpow_neg (by positivity)]
    congr 1; ring
  have h1 : ∫⁻ y in gnomonicSphere ⁻¹' A, ENNReal.ofReal ((1 + ‖y‖ ^ 2) ^ (-((m + 1 : ℝ) / 2))) ∂volume =
      ∫⁻ u in A, ENNReal.ofReal ((u.1 (Fin.last m)) ^ (m + 1 : ℝ))
        ∂(Measure.map (gnomonicSphere (m := m)) (volume : Measure (E m))) := by
    rw [setLIntegral_map hA hu_meas (continuous_gnomonicSphere m).measurable]
    exact setLIntegral_congr_fun ((continuous_gnomonicSphere m).measurable hA) fun y _ => hcomp y
  rw [h1, hvol_map, setLIntegral_withDensity_eq_setLIntegral_mul _ hu_inv_meas hu_meas hA,
    Measure.restrict_apply hA]
  calc ∫⁻ u in A, ENNReal.ofReal ((u.1 (Fin.last m)) ^ (-(m + 1 : ℝ))) *
          ENNReal.ofReal ((u.1 (Fin.last m)) ^ (m + 1 : ℝ))
          ∂((sphereMeasure (m + 1)).restrict (upperHemisphere m))
      = ∫⁻ u in A ∩ upperHemisphere m,
          ENNReal.ofReal ((u.1 (Fin.last m)) ^ (-(m + 1 : ℝ))) *
            ENNReal.ofReal ((u.1 (Fin.last m)) ^ (m + 1 : ℝ)) ∂(sphereMeasure (m + 1)) := by
        rw [Measure.restrict_restrict hA]
    _ = ∫⁻ _ in A ∩ upperHemisphere m, (1 : ℝ≥0∞) ∂(sphereMeasure (m + 1)) := by
        refine setLIntegral_congr_fun (hA.inter (isOpen_upperHemisphere m).measurableSet) fun u hu => ?_
        have hpos : 0 < u.1 (Fin.last m) := hu.2
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hpos.le _), ← Real.rpow_add hpos,
          neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one]
    _ = (sphereMeasure (m + 1)) (A ∩ upperHemisphere m) := by simp

/-- Gnomonic change-of-variables for real integrals of continuous functions supported in `H⁺`. -/
theorem integral_gnomonicSphere_eq {m : ℕ} {f : Sphere (m + 1) → ℝ}
    (hf_meas : AEStronglyMeasurable f ((sphereMeasure (m + 1)).restrict (upperHemisphere m))) :
    ∫ u in upperHemisphere m, f u ∂(sphereMeasure (m + 1)) =
      ∫ y : E m, f (gnomonicSphere y) * (1 + ‖y‖ ^ 2) ^ (-((m + 1 : ℝ) / 2)) ∂volume := by
  have hw_meas : Measurable (fun y : E m => ENNReal.ofReal ((1 + ‖y‖ ^ 2) ^ (-((m + 1 : ℝ) / 2)))) :=
    ENNReal.measurable_ofReal.comp
      ((continuous_const.add (continuous_norm.pow 2)).rpow_const fun y =>
        Or.inl (by positivity : (0 : ℝ) < 1 + ‖y‖ ^ 2).ne').measurable
  rw [← map_gnomonicSphere_withDensity m]
  have hf_meas' : AEStronglyMeasurable f (Measure.map (gnomonicSphere (m := m))
      ((volume : Measure (E m)).withDensity
        (fun y => ENNReal.ofReal ((1 + ‖y‖ ^ 2) ^ (-((m + 1 : ℝ) / 2)))))) := by
    rwa [map_gnomonicSphere_withDensity m]
  rw [integral_map (continuous_gnomonicSphere m).measurable.aemeasurable hf_meas',
    integral_withDensity_eq_integral_toReal_smul hw_meas (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (by positivity) _), smul_eq_mul, mul_comm]

/-! ### Smooth Hessian determinant of `gnomonicSupportFn` for `C²_+` bodies -/

/-- Determinant of a rank-one perturbation `I - α (y ⊗ y)` on `E m`: equals `1 - α ‖y‖²`. -/
private lemma det_id_sub_rankOne {m : ℕ} (α : ℝ) (y : E m) :
    LinearMap.det (LinearMap.id - α • (LinearMap.toSpanSingleton ℝ (E m) y).comp (innerSL ℝ y).toLinearMap) =
      1 - α * ‖y‖ ^ 2 := by
  by_cases hy : y = 0
  · subst hy
    have h0 : (LinearMap.toSpanSingleton ℝ (E m) (0 : E m)).comp (innerSL ℝ (0 : E m)).toLinearMap = 0 := by
      ext v; simp
    rw [h0, smul_zero, sub_zero, LinearMap.det_id, norm_zero]; ring
  · have hm : 0 < m := by
      by_contra h0; push Not at h0
      have hm0 : m = 0 := Nat.eq_zero_of_le_zero h0
      subst hm0; exact hy (Subsingleton.elim y 0)
    let e₀ : E m := ‖y‖⁻¹ • y
    have he₀_norm : ‖e₀‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg y)),
        inv_mul_cancel₀ (norm_pos_iff.mpr hy).ne']
    let S : Submodule ℝ (E m) := ℝ ∙ e₀
    have hfinS : Module.finrank ℝ S = 1 := finrank_span_singleton (by
      intro h0; rw [h0, norm_zero] at he₀_norm; norm_num at he₀_norm)
    have hfinO : Module.finrank ℝ Sᗮ = m - 1 := by
      have := Submodule.finrank_add_finrank_orthogonal S
      rw [finrank_euclideanSpace_fin, hfinS] at this; omega
    let bO : OrthonormalBasis (Fin (m - 1)) ℝ Sᗮ := stdOrthonormalBasis ℝ Sᗮ |>.reindex (finCongr hfinO)
    let f : Fin m → E m := fun i =>
      if h : i.val = 0 then e₀ else (bO ⟨i.val - 1, by omega⟩ : E m)
    have hf_orth : Orthonormal ℝ f := by
      rw [orthonormal_iff_ite]
      intro i j
      dsimp only [f]
      by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
      · have hij : i = j := Fin.ext (by omega)
        subst hij
        simp [hi, he₀_norm]
      · have hij : i ≠ j := fun h => hj (by rw [← h, hi])
        simp only [hi, hj, ↓reduceDIte, hij, ↓reduceIte]
        have hmem := (bO ⟨j.val - 1, by omega⟩).2
        rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hmem
        exact hmem
      · have hij : i ≠ j := fun h => hi (by rw [h, hj])
        simp only [hi, hj, ↓reduceDIte, hij, ↓reduceIte]
        have hmem := (bO ⟨i.val - 1, by omega⟩).2
        rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hmem
        exact hmem
      · simp only [hi, hj, ↓reduceDIte]
        have h1 := (orthonormal_iff_ite.mp bO.orthonormal) ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩
        change ⟪(bO ⟨i.val - 1, by omega⟩ : E m), (bO ⟨j.val - 1, by omega⟩ : E m)⟫ = _
        have h2 : (⟨i.val - 1, by omega⟩ : Fin (m - 1)) = ⟨j.val - 1, by omega⟩ ↔ i = j := by
          constructor
          · intro h; apply Fin.ext; have := congrArg Fin.val h; dsimp at this; omega
          · intro h; subst h; rfl
        simpa [h2] using h1
    have hB_span : ⊤ ≤ Submodule.span ℝ (Set.range f) := by
      have htop : Submodule.span ℝ (Set.range f) = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        rw [finrank_span_eq_card hf_orth.linearIndependent, Fintype.card_fin, finrank_euclideanSpace_fin]
      exact htop.ge
    let b : Module.Basis (Fin m) ℝ (E m) := Module.Basis.mk hf_orth.linearIndependent hB_span
    have hb_apply : ∀ i : Fin m, b i = f i := fun i => by
      simp [b, Module.Basis.mk_apply]
    let T : E m →ₗ[ℝ] E m :=
      LinearMap.id - α • (LinearMap.toSpanSingleton ℝ (E m) y).comp (innerSL ℝ y).toLinearMap
    have hT_apply : ∀ i : Fin m, T (b i) = (if i = ⟨0, hm⟩ then 1 - α * ‖y‖ ^ 2 else 1) • b i := by
      intro i
      rw [hb_apply i]; dsimp only [T, f]
      by_cases hi : i.val = 0
      · have hi0 : i = ⟨0, hm⟩ := Fin.ext hi
        simp only [hi0, ↓reduceDIte, ↓reduceIte]
        simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply, LinearMap.comp_apply,
          ContinuousLinearMap.coe_coe, innerSL_apply_apply, LinearMap.toSpanSingleton_apply]
        have hy_eq : y = ‖y‖ • e₀ := by
          simp [e₀, smul_smul, mul_inv_cancel₀ (norm_pos_iff.mpr hy).ne']
        have hin : ⟪y, e₀⟫ = ‖y‖ := by
          conv_lhs => rw [hy_eq]
          rw [real_inner_smul_left, real_inner_self_eq_norm_sq, he₀_norm]; ring
        rw [hin]
        conv_lhs => rw [hy_eq]
        rw [smul_smul, smul_smul, sub_smul, one_smul, ← hy_eq]
        congr 1; congr 1; ring
      · have hi0 : i ≠ ⟨0, hm⟩ := fun h => hi (congrArg Fin.val h)
        simp only [hi, hi0, ↓reduceDIte, ↓reduceIte, one_smul]
        simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply, LinearMap.comp_apply,
          ContinuousLinearMap.coe_coe, innerSL_apply_apply, LinearMap.toSpanSingleton_apply]
        have hy_eq : y = ‖y‖ • e₀ := by
          simp [e₀, smul_smul, mul_inv_cancel₀ (norm_pos_iff.mpr hy).ne']
        have hmem := (bO ⟨i.val - 1, by omega⟩).2
        rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hmem
        have hin : ⟪y, (bO ⟨i.val - 1, by omega⟩ : E m)⟫ = 0 := by
          rw [hy_eq, real_inner_smul_left, real_inner_comm, hmem, mul_zero]
        rw [hin, zero_smul, smul_zero, sub_zero]
    rw [← LinearMap.det_toMatrix b]
    have hmat : LinearMap.toMatrix b b T =
        Matrix.diagonal (fun i : Fin m => if i = ⟨0, hm⟩ then 1 - α * ‖y‖ ^ 2 else 1) := by
      ext i j
      rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply, hT_apply j, map_smul, smul_apply,
        smul_eq_mul, b.repr_self]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    rw [hmat, Matrix.det_diagonal]
    simp

/-- For a `C²_+` convex body `M` in `E (m + 1)`, the gnomonic support function `u = h_M(·, 1)`
is `C²` on `E m` and its Hessian determinant equals `(1 + ‖y‖²)^{-(m+2)/2} * (M.gaussCurvature (gnomonicSphere y))⁻¹`. -/
theorem det_fderiv_grad_gnomonicSupportFn_of_isC2Plus {m : ℕ}
    {M : ConvexBody (E (m + 1))} (hM : M.IsC2Plus) (y : E m) :
    ContDiff ℝ 2 (gnomonicSupportFn M (LinearIsometryEquiv.refl ℝ (E (m + 1)))) ∧
    (fderiv ℝ (∇ (gnomonicSupportFn M (LinearIsometryEquiv.refl ℝ (E (m + 1))))) y).det =
      (1 + ‖y‖ ^ 2) ^ (-((m + 2 : ℝ) / 2)) * (M.gaussCurvature (gnomonicSphere y))⁻¹ := by
  let h : E (m + 1) → ℝ := M.innerSupportFun
  let u : E m → ℝ := gnomonicSupportFn M (LinearIsometryEquiv.refl ℝ (E (m + 1)))
  have hu_eq : u = h ∘ gnomonicLift := funext fun z => by
    dsimp [u, h, gnomonicSupportFn]
    exact supportFn_eq_innerSupportFun M (gnomonicLift z)
  have hh_cd : ContDiffOn ℝ 2 h ({0}ᶜ : Set (E (m + 1))) := (ConvexBody.isC2Plus_iff.mp hM).1
  have hh_hom : ∀ z (c : ℝ), 0 ≤ c → h (c • z) = c * h z := fun z _ hc =>
    M.innerSupportFun_smul_of_nonneg z hc
  have hu_cd : ContDiff ℝ 2 u := by
    rw [hu_eq, ← contDiffOn_univ]
    exact hh_cd.comp ((contDiff_gnomonicLift m).of_le (by simp)).contDiffOn
      fun z _ => gnomonicLift_ne_zero z
  refine ⟨hu_cd, ?_⟩
  -- Compute `∇ u z = gnomonicProj m (∇ h (gnomonicLift z))`.
  have hgrad_u : ∇ u = fun z : E m => gnomonicProj m (∇ h (gnomonicLift z)) := by
    funext z
    have hh_diff : DifferentiableAt ℝ h (gnomonicLift z) :=
      (hh_cd.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds (gnomonicLift_ne_zero z))).differentiableAt (by norm_num)
    have hfd_u : HasFDerivAt u ((fderiv ℝ h (gnomonicLift z)).comp (gnomonicEmbed m).toContinuousLinearMap) z := by
      rw [hu_eq]
      exact hh_diff.hasFDerivAt.comp z (hasFDerivAt_gnomonicLift z)
    have hgrad_at : HasGradientAt u (gnomonicProj m (∇ h (gnomonicLift z))) z := by
      rw [hasGradientAt_iff_hasFDerivAt]
      convert hfd_u using 1
      ext v
      simp only [InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.comp_apply,
        LinearIsometry.coe_toContinuousLinearMap, ← inner_gnomonicEmbed_right]
      have hgh := hh_diff.hasGradientAt.hasFDerivAt.fderiv
      rw [hgh]; rfl
    exact hgrad_at.gradient
  -- Differentiate `∇ u` at `y`.
  have hgrad_h_diff : DifferentiableAt ℝ (∇ h) (gnomonicLift y) := by
    have hcd1 : ContDiffOn ℝ 1 (∇ h) ({0}ᶜ : Set (E (m + 1))) :=
      (InnerProductSpace.toDual ℝ (E (m + 1))).symm.contDiff.comp_contDiffOn
        (hh_cd.fderiv_of_isOpen isClosed_singleton.isOpen_compl le_rfl)
    exact (hcd1.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds (gnomonicLift_ne_zero y))).differentiableAt one_ne_zero
  have hfd_grad_u : fderiv ℝ (∇ u) y =
      (gnomonicProj m).toContinuousLinearMap.comp
        ((fderiv ℝ (∇ h) (gnomonicLift y)).comp (gnomonicEmbed m).toContinuousLinearMap) := by
    rw [hgrad_u]
    exact ((gnomonicProj m).toContinuousLinearMap.hasFDerivAt.comp y
      (hgrad_h_diff.hasFDerivAt.comp y (hasFDerivAt_gnomonicLift y))).fderiv
  -- Scale by `r = ‖gnomonicLift y‖` using `(-1)`-homogeneity of `D² h`.
  set r : ℝ := ‖gnomonicLift y‖
  have hr_pos : 0 < r := norm_gnomonicLift_pos y
  set w0 : E (m + 1) := (gnomonicSphere y).1
  have hw0_norm : ‖w0‖ = 1 := mem_sphere_zero_iff_norm.mp (gnomonicSphere y).2
  have hw0_ne : w0 ≠ 0 := norm_pos_iff.mp (by rw [hw0_norm]; exact one_pos)
  have hlift_eq : gnomonicLift y = r • w0 := by
    change gnomonicLift y = r • (r⁻¹ • gnomonicLift y)
    rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
  have hhom_hess : fderiv ℝ (∇ h) (gnomonicLift y) = r⁻¹ • fderiv ℝ (∇ h) w0 := by
    rw [hlift_eq]
    exact ConvexBody.fderiv_gradient_smul_of_pos hh_cd hh_hom hw0_ne hr_pos
  -- Factor `gnomonicProj ∘ D² h(w0) ∘ gnomonicEmbed` through `(ℝ ∙ w0)ᗮ`.
  let Sw0 : Submodule ℝ (E (m + 1)) := (ℝ ∙ w0)ᗮ
  have hfinSw0 : Module.finrank ℝ Sw0 = m := by
    have := ConvexBody.finrank_orth_span_sphere (Nat.succ_pos m) (gnomonicSphere y)
    simpa [Sw0, w0] using this
  let bw0 : OrthonormalBasis (Fin m) ℝ Sw0 := (stdOrthonormalBasis ℝ Sw0).reindex (finCongr hfinSw0)
  let P : E m →ₗ[ℝ] Sw0 := Sw0.orthogonalProjectionOnto.toLinearMap.comp (gnomonicEmbed m).toLinearMap
  let P_adj : Sw0 →ₗ[ℝ] E m := (gnomonicProj m).comp Sw0.subtype
  let L : E m →ₗ[ℝ] E m := (bw0.repr.toLinearEquiv : Sw0 →ₗ[ℝ] E m).comp P
  let L_adj : E m →ₗ[ℝ] E m := P_adj.comp (bw0.repr.symm.toLinearEquiv : E m →ₗ[ℝ] Sw0)
  let T : Sw0 →ₗ[ℝ] Sw0 := ConvexBody.tangentialHessian h w0
  let T_conj : E m →ₗ[ℝ] E m :=
    (bw0.repr.toLinearEquiv : Sw0 →ₗ[ℝ] E m).comp (T.comp (bw0.repr.symm.toLinearEquiv : E m →ₗ[ℝ] Sw0))
  have hfactor : (fderiv ℝ (∇ u) y : E m →ₗ[ℝ] E m) = r⁻¹ • (L_adj.comp (T_conj.comp L)) := by
    apply LinearMap.ext; intro v
    change (fderiv ℝ (∇ u) y v) = r⁻¹ • L_adj (T_conj (L v))
    rw [hfd_grad_u, hhom_hess]
    change gnomonicProj m ((r⁻¹ • fderiv ℝ (∇ h) w0) (gnomonicEmbed m v)) = r⁻¹ • L_adj (T_conj (L v))
    rw [smul_apply, map_smul]
    congr 1
    dsimp only [L_adj, T_conj, L, P_adj, P, T]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearIsometryEquiv.coe_toLinearEquiv,
      LinearIsometryEquiv.symm_apply_apply, Submodule.coe_subtype]
    congr 1
    -- Show `fderiv ℝ (∇ h) w0 (gnomonicEmbed m v) = (tangentialHessian h w0 (orthogonalProjectionOnto (gnomonicEmbed m v)) : E (m + 1))`.
    rw [ConvexBody.coe_tangentialHessian_eq hh_cd hh_hom hw0_ne]
    have hdecomp : gnomonicEmbed m v =
        ((Sw0.orthogonalProjectionOnto (gnomonicEmbed m v) : Sw0) : E (m + 1)) + ⟪gnomonicEmbed m v, w0⟫ • w0 := by
      have h1 := Submodule.starProjection_add_starProjection_orthogonal (K := ℝ ∙ w0) (gnomonicEmbed m v)
      have h2 : ((ℝ ∙ w0).starProjection (gnomonicEmbed m v) : E (m + 1)) = ⟪gnomonicEmbed m v, w0⟫ • w0 := by
        rw [Submodule.starProjection_unit_singleton _ hw0_norm, real_inner_comm]
      rw [h2] at h1
      rw [add_comm (⟪gnomonicEmbed m v, w0⟫ • w0)] at h1
      exact h1.symm
    conv_lhs => rw [hdecomp]
    rw [map_add, map_smul, ConvexBody.fderiv_gradient_self hh_cd hh_hom hw0_ne, smul_zero, add_zero]
    rfl
  have hdet_u : (fderiv ℝ (∇ u) y).det =
      r⁻¹ ^ m * (LinearMap.det (L_adj.comp L) * LinearMap.det T) := by
    change LinearMap.det (fderiv ℝ (∇ u) y : E m →ₗ[ℝ] E m) = _
    have hT_det : LinearMap.det T_conj = LinearMap.det T := LinearMap.det_conj T bw0.repr.toLinearEquiv
    rw [hfactor, LinearMap.det_smul, finrank_euclideanSpace_fin,
      LinearMap.det_comp, LinearMap.det_comp, hT_det, LinearMap.det_comp]
    ring
  have hLadjL : L_adj.comp L =
      LinearMap.id - (r⁻¹ ^ 2) • (LinearMap.toSpanSingleton ℝ (E m) y).comp (innerSL ℝ y).toLinearMap := by
    apply LinearMap.ext; intro v
    apply ext_inner_right ℝ; intro w
    have hP_coe : ∀ a : E m, ((P a : Sw0) : E (m + 1)) = Sw0.starProjection (gnomonicEmbed m a) := fun _ => rfl
    have hP_eq : ∀ a : E m, ((P a : Sw0) : E (m + 1)) = gnomonicEmbed m a - ⟪gnomonicEmbed m a, w0⟫ • w0 := fun a => by
      rw [hP_coe]
      have h1 := Submodule.starProjection_add_starProjection_orthogonal (K := ℝ ∙ w0) (gnomonicEmbed m a)
      have h2 : ((ℝ ∙ w0).starProjection (gnomonicEmbed m a) : E (m + 1)) = ⟪gnomonicEmbed m a, w0⟫ • w0 := by
        rw [Submodule.starProjection_unit_singleton _ hw0_norm, real_inner_comm]
      rw [h2] at h1
      exact eq_sub_of_add_eq' h1
    have h1 : ⟪(L_adj.comp L) v, w⟫ = ⟪(P v : E (m + 1)), (P w : E (m + 1))⟫ := by
      dsimp only [L_adj, L, P_adj]
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearIsometryEquiv.coe_toLinearEquiv,
        LinearIsometryEquiv.symm_apply_apply, Submodule.coe_subtype]
      rw [← inner_gnomonicEmbed_right]
      have horth : ⟪((P v : Sw0) : E (m + 1)), ⟪gnomonicEmbed m w, w0⟫ • w0⟫ = 0 := by
        rw [real_inner_smul_right, Submodule.mem_orthogonal_singleton_iff_inner_left.mp (P v).2, mul_zero]
      have hdecomp : gnomonicEmbed m w = ((P w : Sw0) : E (m + 1)) + ⟪gnomonicEmbed m w, w0⟫ • w0 := by
        rw [hP_eq w, sub_add_cancel]
      conv_lhs => rw [hdecomp]
      rw [inner_add_right, horth, add_zero]
    have hin_w0 : ∀ a : E m, ⟪gnomonicEmbed m a, w0⟫ = r⁻¹ * ⟪y, a⟫ := fun a => by
      change ⟪gnomonicEmbed m a, r⁻¹ • (gnomonicEmbed m y + northPoleVec m)⟫ = _
      rw [real_inner_smul_right, inner_add_right, inner_gnomonicEmbed_northPoleVec, add_zero,
        (gnomonicEmbed m).inner_map_map, real_inner_comm]
    have hin_w0' : ∀ a : E m, ⟪w0, gnomonicEmbed m a⟫ = r⁻¹ * ⟪y, a⟫ := fun a => by
      rw [real_inner_comm, hin_w0]
    rw [h1, hP_eq v, hP_eq w, inner_sub_left, inner_sub_right, inner_sub_right,
      (gnomonicEmbed m).inner_map_map, real_inner_smul_right, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hw0_norm, one_pow,
      mul_one, hin_w0 v, hin_w0 w, hin_w0' w]
    simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      ContinuousLinearMap.coe_coe, innerSL_apply_apply, LinearMap.toSpanSingleton_apply,
      inner_sub_left, real_inner_smul_left]
    ring
  have hdet_L : LinearMap.det (L_adj.comp L) = r⁻¹ ^ 2 := by
    rw [hLadjL, det_id_sub_rankOne]
    have hr2 : r ^ 2 = 1 + ‖y‖ ^ 2 := norm_sq_gnomonicLift y
    field_simp [hr_pos.ne']
    linarith
  rw [hdet_u, hdet_L, ConvexBody.IsC2Plus.det_tangentialHessian_eq_inv_gaussCurvature hM (gnomonicSphere y)]
  rw [← mul_assoc]
  congr 1
  have hr2 : r ^ 2 = 1 + ‖y‖ ^ 2 := norm_sq_gnomonicLift y
  rw [← pow_add, inv_pow, ← Real.rpow_natCast r (m + 2), ← Real.rpow_neg hr_pos.le,
    show r = (1 + ‖y‖ ^ 2) ^ ((1 : ℝ) / 2) by rw [← Real.sqrt_eq_rpow, ← norm_gnomonicLift],
    ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 1 + ‖y‖ ^ 2)]
  congr 1; push_cast; ring

/-- For a `C²_+` convex body `M` in `E (m + 1)`, its top area measure `areaMeasure m M` equals
`sphereMeasure (m + 1)` with density `u ↦ (M.gaussCurvature u)⁻¹`. -/
theorem areaMeasure_top_eq_withDensity_of_isC2Plus {m : ℕ}
    {M : ConvexBody (E (m + 1))} (hM : M.IsC2Plus) :
    ConvexBody.areaMeasure m M =
      (sphereMeasure (m + 1)).withDensity
        (fun u : Sphere (m + 1) => ENNReal.ofReal (M.gaussCurvature u)⁻¹) := by
  have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
  have h1 := ConvexBody.mixedAreaMeasure_eq_withDensity_of_isC2Plus (n := m + 1) hm1
    (C := fun _ : Fin m => M) (fun _ => hM)
  have harea : ConvexBody.areaMeasure m M = ConvexBody.mixedAreaMeasure (fun _ : Fin m => M) := by
    rw [ConvexBody.areaMeasure_def]
    congr 1; funext i; simp
  rw [harea, h1]
  refine withDensity_congr_ae (Eventually.of_forall fun u => ?_)
  dsimp only
  congr 1
  rw [LinearMap.mixedDiscriminant_const,
    ConvexBody.IsC2Plus.det_tangentialHessian_eq_inv_gaussCurvature hM u]

/-- For a `C²_+` body `M`, the integral of any compactly supported continuous function `ψ : E m → ℝ`
against `MA_{u_M}` equals the spherical integral of `(ψ ∘ gnomonicSphereInv) * u_{m+1}` against `areaMeasure m M`. -/
private lemma integral_mongeAmpere_gnomonic_of_isC2Plus {m : ℕ}
    {M : ConvexBody (E (m + 1))} (hM : M.IsC2Plus)
    {ψ : E m → ℝ} (hψ_cont : Continuous ψ) (hψ_supp : HasCompactSupport ψ) :
    ∫ y : E m, ψ y ∂(TauCeti.mongeAmpereMeasure volume
        (fun y : E m => (gnomonicSupportFn M (LinearIsometryEquiv.refl ℝ (E (m + 1))) y : EReal))) =
      ∫ u : Sphere (m + 1),
        (if 0 < u.1 (Fin.last m) then ψ (gnomonicSphereInv u) * u.1 (Fin.last m) else 0)
        ∂(ConvexBody.areaMeasure m M) := by
  let uM := gnomonicSupportFn M (LinearIsometryEquiv.refl ℝ (E (m + 1)))
  have hdet_each := fun y => det_fderiv_grad_gnomonicSupportFn_of_isC2Plus hM y
  have hu_cd : ContDiff ℝ 2 uM := (hdet_each 0).1
  have hu_conv : ConvexOn ℝ Set.univ uM := convexOn_gnomonicSupportFn M _
  have hgrad_cd : ContDiff ℝ 1 (∇ uM) :=
    (InnerProductSpace.toDual ℝ (E m)).symm.contDiff.comp (hu_cd.fderiv_right (m := 1) le_rfl)
  have hMA : TauCeti.mongeAmpereMeasure volume (fun y : E m => (uM y : EReal)) =
      (volume : Measure (E m)).withDensity (fun y => ENNReal.ofReal (fderiv ℝ (∇ uM) y).det) := by
    have h := TauCeti.mongeAmpereMeasure_ite_eq_withDensity_det (μ := (volume : Measure (E m)))
      isOpen_univ hu_conv (hu_cd.differentiable (by norm_num)).differentiableOn
      (hgrad_cd.differentiable one_ne_zero).differentiableOn
    simpa only [Set.mem_univ, ↓reduceIte, Measure.restrict_univ] using h
  have hdet_meas : Measurable (fun y : E m => ENNReal.ofReal (fderiv ℝ (∇ uM) y).det) :=
    ENNReal.measurable_ofReal.comp
      (ContinuousLinearMap.continuous_det.comp (hgrad_cd.continuous_fderiv one_ne_zero)).measurable
  rw [hMA, integral_withDensity_eq_integral_toReal_smul hdet_meas
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hdet_nn : ∀ y : E m, 0 ≤ (fderiv ℝ (∇ uM) y).det := fun y => by
    rw [(hdet_each y).2]
    exact mul_nonneg (Real.rpow_nonneg (by positivity) _)
      (inv_nonneg.mpr (hM.gaussCurvature_pos (gnomonicSphere y)).le)
  have hLHS : ∫ y : E m, (ENNReal.ofReal (fderiv ℝ (∇ uM) y).det).toReal • ψ y ∂volume =
      ∫ y : E m, (ψ y * (gnomonicSphere y).1 (Fin.last m) * (M.gaussCurvature (gnomonicSphere y))⁻¹) *
        (1 + ‖y‖ ^ 2) ^ (-((m + 1 : ℝ) / 2)) ∂volume := by
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (hdet_nn y), smul_eq_mul, (hdet_each y).2, gnomonicSphere_apply_last,
      Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity)]
    have hexp : (1 + ‖y‖ ^ 2) ^ (-((m + 2 : ℝ) / 2)) =
        (1 + ‖y‖ ^ 2) ^ (-(1 / 2 : ℝ)) * (1 + ‖y‖ ^ 2) ^ (-((m + 1 : ℝ) / 2)) := by
      rw [← Real.rpow_add (by positivity : (0 : ℝ) < 1 + ‖y‖ ^ 2)]
      congr 1; ring
    rw [hexp]; ring
  rw [hLHS]
  -- Rewrite RHS using `integral_mixedAreaMeasure_eq_integral_of_isC2Plus` and `integral_gnomonicSphere_eq`.
  let G : Sphere (m + 1) → ℝ := fun u =>
    if 0 < u.1 (Fin.last m) then ψ (gnomonicSphereInv u) * u.1 (Fin.last m) else 0
  have hG_cont : Continuous G := by
    obtain ⟨R, hR⟩ := hψ_supp.isBounded.subset_closedBall (0 : E m)
    refine continuous_iff_continuousAt.mpr fun u => ?_
    by_cases hu : 0 < u.1 (Fin.last m)
    · have hev : G =ᶠ[𝓝 u] fun v => ψ (gnomonicSphereInv v) * v.1 (Fin.last m) := by
        filter_upwards [(isOpen_upperHemisphere m).mem_nhds hu] with v hv
        exact ite_eq_left_iff.mpr fun h => (h hv).elim
      exact (((hψ_cont.comp_continuousOn (continuousOn_gnomonicSphereInv m)).mul
        (((PiLp.continuous_apply 2 _ (Fin.last m)).comp continuous_subtypeVal).continuousOn)).continuousAt
          ((isOpen_upperHemisphere m).mem_nhds hu)).congr hev.symm
    · -- Near `u ∉ H⁺`, `u_{m+1} ≤ 0`, so whenever `v ∈ H⁺` is close to `u`, `‖gnomonicSphereInv v‖ > R`, hence `ψ = 0`.
      let ε : ℝ := (2 * Real.sqrt (1 + R ^ 2))⁻¹
      have hε_pos : 0 < ε := by positivity
      have hev : G =ᶠ[𝓝 u] fun _ => (0 : ℝ) := by
        have hopen : IsOpen {v : Sphere (m + 1) | v.1 (Fin.last m) < ε} :=
          isOpen_lt ((PiLp.continuous_apply 2 _ (Fin.last m)).comp continuous_subtypeVal) continuous_const
        have hu_mem : u ∈ {v : Sphere (m + 1) | v.1 (Fin.last m) < ε} := by
          change u.1 (Fin.last m) < ε
          have hle : u.1 (Fin.last m) ≤ 0 := not_lt.mp hu
          linarith
        filter_upwards [hopen.mem_nhds hu_mem] with v hv
        by_cases hvH : 0 < v.1 (Fin.last m)
        · dsimp only [G]; rw [ite_eq_left_iff.mpr fun h => (h hvH).elim]
          have hnorm_gt : R < ‖gnomonicSphereInv v‖ := by
            have hlast : v.1 (Fin.last m) = (Real.sqrt (1 + ‖gnomonicSphereInv v‖ ^ 2))⁻¹ := by
              have h1 := gnomonicSphere_apply_last (gnomonicSphereInv v)
              rwa [gnomonicSphere_gnomonicSphereInv hvH] at h1
            rw [hlast] at hv
            have hsqrt_gt : 2 * Real.sqrt (1 + R ^ 2) < Real.sqrt (1 + ‖gnomonicSphereInv v‖ ^ 2) := by
              rw [inv_lt_inv₀ (Real.sqrt_pos.mpr (by positivity)) (by positivity)] at hv
              exact hv
            have hsq : (2 * Real.sqrt (1 + R ^ 2)) ^ 2 < (Real.sqrt (1 + ‖gnomonicSphereInv v‖ ^ 2)) ^ 2 :=
              sq_lt_sq' (by linarith [Real.sqrt_nonneg (1 + R ^ 2), Real.sqrt_nonneg (1 + ‖gnomonicSphereInv v‖ ^ 2)]) hsqrt_gt
            rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hsq
            nlinarith [norm_nonneg (gnomonicSphereInv v), sq_nonneg R]
          have hnot : gnomonicSphereInv v ∉ tsupport ψ := fun hm => by
            have := mem_closedBall_zero_iff.mp (hR hm); linarith
          rw [image_eq_zero_of_notMem_tsupport hnot, zero_mul]
        · dsimp only [G]; exact ite_eq_right_iff.mpr fun h => (hvH h).elim
      exact continuousAt_const.congr hev.symm
  have hcurv_cont_on : ContinuousOn (fun u : Sphere (m + 1) => (M.gaussCurvature u)⁻¹) (upperHemisphere m) := by
    have hcont_y : Continuous (fun y : E m => (1 + ‖y‖ ^ 2) ^ ((m + 2 : ℝ) / 2) * (fderiv ℝ (∇ uM) y).det) :=
      ((continuous_const.add (continuous_norm.pow 2)).rpow_const fun y =>
        Or.inl (by positivity : (0 : ℝ) < 1 + ‖y‖ ^ 2).ne').mul
        (ContinuousLinearMap.continuous_det.comp (hgrad_cd.continuous_fderiv one_ne_zero))
    refine (hcont_y.comp_continuousOn (continuousOn_gnomonicSphereInv m)).congr fun u hu => ?_
    dsimp only [Function.comp_apply]
    set y := gnomonicSphereInv u
    have huy : gnomonicSphere y = u := gnomonicSphere_gnomonicSphereInv hu
    have hdet := (hdet_each y).2
    rw [huy] at hdet
    rw [hdet, ← mul_assoc, ← Real.rpow_add (by positivity : (0 : ℝ) < 1 + ‖y‖ ^ 2),
      add_neg_cancel, Real.rpow_zero, one_mul]
  have harea : ConvexBody.areaMeasure m M = ConvexBody.mixedAreaMeasure (fun _ : Fin m => M) := by
    rw [ConvexBody.areaMeasure_def]; congr 1; funext i; simp
  have hRHS_eq : ∫ u : Sphere (m + 1), G u ∂(ConvexBody.areaMeasure m M) =
      ∫ u in upperHemisphere m, G u * (M.gaussCurvature u)⁻¹ ∂(sphereMeasure (m + 1)) := by
    rw [harea, ConvexBody.integral_mixedAreaMeasure_eq_integral_of_isC2Plus (n := m + 1) (Nat.succ_pos m)
      (C := fun _ : Fin m => M) (fun _ => hM) G,
      ← integral_indicator (isOpen_upperHemisphere m).measurableSet]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    dsimp only
    rw [LinearMap.mixedDiscriminant_const,
      ConvexBody.IsC2Plus.det_tangentialHessian_eq_inv_gaussCurvature hM u]
    by_cases hu : u ∈ upperHemisphere m
    · rw [Set.indicator_of_mem hu]
    · rw [Set.indicator_of_notMem hu]; dsimp only [G]
      rw [ite_eq_right_iff.mpr fun h => ((show ¬ 0 < u.1 (Fin.last m) from hu) h).elim, zero_mul]
  change _ = ∫ u : Sphere (m + 1), G u ∂(ConvexBody.areaMeasure m M)
  rw [hRHS_eq, integral_gnomonicSphere_eq (f := fun u => G u * (M.gaussCurvature u)⁻¹)
    ((hG_cont.continuousOn.mul hcurv_cont_on).aestronglyMeasurable (isOpen_upperHemisphere m).measurableSet)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only [G]
  rw [ite_eq_left_iff.mpr fun h => (h (show 0 < (gnomonicSphere y).1 (Fin.last m) from
    gnomonicSphere_mem_upperHemisphere y)).elim, gnomonicSphereInv_gnomonicSphere]

/-- Explicit continuous compactly supported Urysohn-type bump function on `E m`:
equals `1` on `K` and vanishes outside `{x | infDist x K < δ}`. -/
private def distBump {m : ℕ} (K : Set (E m)) (δ : ℝ) (x : E m) : ℝ :=
  max 0 (1 - Metric.infDist x K / δ)

private lemma continuous_distBump {m : ℕ} (K : Set (E m)) (δ : ℝ) :
    Continuous (distBump K δ) :=
  continuous_const.max (continuous_const.sub ((Metric.continuous_infDist_pt K).div_const δ))

private lemma distBump_mem_Icc {m : ℕ} (K : Set (E m)) {δ : ℝ} (hδ : 0 < δ) (x : E m) :
    0 ≤ distBump K δ x ∧ distBump K δ x ≤ 1 := by
  refine ⟨le_max_left _ _, max_le zero_le_one ?_⟩
  have := div_nonneg (Metric.infDist_nonneg (x := x) (s := K)) hδ.le
  linarith

private lemma distBump_eq_one_of_mem {m : ℕ} {K : Set (E m)} {δ : ℝ} {x : E m} (hx : x ∈ K) :
    distBump K δ x = 1 := by
  simp [distBump, Metric.infDist_zero_of_mem hx]

private lemma distBump_eq_zero_of_ge {m : ℕ} {K : Set (E m)} {δ : ℝ} (hδ : 0 < δ)
    {x : E m} (hx : δ ≤ Metric.infDist x K) : distBump K δ x = 0 := by
  have : 1 ≤ Metric.infDist x K / δ := (one_le_div hδ).mpr hx
  simp [distBump, sub_nonpos.mpr this]

/-! ### Main Aleksandrov Monge–Ampère identity for general convex bodies -/

/-- Orthogonal invariance of curvature functions: if `L` has curvature function `f_L` and `Q` is
orthogonal, then `Q⁻¹ L` has curvature function `f_L ∘ Q`. -/
private lemma hasCurvatureFn_linearImage_orth {m : ℕ} (hm : 1 ≤ m)
    {L : ConvexBody (E (m + 1))} {f_L : PosContSphere (m + 1)}
    (hfL : (mixedVolumeContext (by omega : 2 ≤ m + 1)).HasCurvatureFn L f_L)
    (Q : E (m + 1) ≃ₗᵢ[ℝ] E (m + 1)) :
    (mixedVolumeContext (by omega : 2 ≤ m + 1)).HasCurvatureFn
      (linearImage (Q.symm : E (m + 1) →ₗ[ℝ] E (m + 1)) L)
      { toFun := fun u => f_L (sphereHomeomorphOfLinearIsometryEquiv Q u)
        continuous' := f_L.continuous.comp (sphereHomeomorphOfLinearIsometryEquiv Q).continuous
        pos' := fun u => f_L.pos _ } := by
  let L' : ConvexBody (E (m + 1)) := linearImage (Q.symm : E (m + 1) →ₗ[ℝ] E (m + 1)) L
  intro K hK
  have hV1 : (mixedVolumeContext (by omega : 2 ≤ m + 1)).V₁ L' K =
      (mixedVolumeContext (by omega : 2 ≤ m + 1)).V₁ L
        (linearImage (Q : E (m + 1) →ₗ[ℝ] E (m + 1)) K) := by
    have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
    have hn_pos : (0 : ℝ) < (m + 1 : ℕ) := Nat.cast_pos.mpr hm1
    have hmv_eq : ∀ A B : ConvexBody (E (m + 1)),
        ConvexBody.mixedQuermassintegral 0 A B =
          ConvexBody.mixedVolume (fun r : Fin (m + 1) => if r.val < m then A else B) := by
      intro A B
      rw [ConvexBody.mixedQuermassintegral_def]
      congr 1; funext r
      have hr : r.val < m + 1 := r.isLt
      by_cases h1 : r.val < m
      · have hlt : r.val + 0 + 1 < m + 1 := by omega
        simp [h1, hlt]
      · have heq : r.val + 0 + 1 = m + 1 := by omega
        simp [h1, heq]
    have hd1 := ConvexBody.hasDerivWithinAt_volume_real_add_smul hm1 L' K
    have hd2 := ConvexBody.hasDerivWithinAt_volume_real_add_smul hm1 L
      (linearImage (Q : E (m + 1) →ₗ[ℝ] E (m + 1)) K)
    have hfun_eq : ∀ t : ℝ,
        (volume : Measure (E (m + 1))).real (((L' + max t 0 • K : ConvexBody (E (m + 1))) : Set (E (m + 1)))) =
        (volume : Measure (E (m + 1))).real
          (((L + max t 0 • linearImage (Q : E (m + 1) →ₗ[ℝ] E (m + 1)) K : ConvexBody (E (m + 1))) : Set (E (m + 1)))) := by
      intro t
      have hbody : (L + max t 0 • linearImage (Q : E (m + 1) →ₗ[ℝ] E (m + 1)) K : ConvexBody (E (m + 1))) =
          linearImage (Q : E (m + 1) →ₗ[ℝ] E (m + 1)) (L' + max t 0 • K) := by
        apply ConvexBody.ext; ext z
        simp only [ConvexBody.coe_add, ConvexBody.coe_smul, coe_linearImage, Set.mem_add,
          Set.mem_smul_set, Set.mem_image]
        constructor
        · rintro ⟨x, hx, _, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
          refine ⟨Q.symm x + max t 0 • y, ⟨Q.symm x, ⟨x, hx, rfl⟩, max t 0 • y, ⟨y, hy, rfl⟩, rfl⟩, ?_⟩
          change Q (Q.symm x + max t 0 • y) = x + max t 0 • Q y
          rw [map_add, map_smul, Q.apply_symm_apply]
        · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
          refine ⟨x, hx, max t 0 • Q y, ⟨Q y, ⟨y, hy, rfl⟩, rfl⟩, ?_⟩
          change x + max t 0 • Q y = Q (Q.symm x + max t 0 • y)
          rw [map_add, map_smul, Q.apply_symm_apply]
      rw [hbody, coe_linearImage, Measure.real, Measure.real]
      congr 1
      have himg : (Q : E (m + 1) →ₗ[ℝ] E (m + 1)) '' ((L' + max t 0 • K : ConvexBody (E (m + 1))) : Set (E (m + 1))) =
          Q.symm ⁻¹' ((L' + max t 0 • K : ConvexBody (E (m + 1))) : Set (E (m + 1))) := by
        ext z; simp only [Set.mem_image, Set.mem_preimage]
        exact ⟨by rintro ⟨x, hx, rfl⟩; simpa using hx, fun hz => ⟨Q.symm z, hz, Q.apply_symm_apply z⟩⟩
      rw [himg]
      exact (Q.symm.measurePreserving.measure_preimage_emb Q.symm.toHomeomorph.measurableEmbedding _).symm
    have hd2' := hd2.congr (fun t _ => hfun_eq t) (hfun_eq 0)
    have heq_deriv := (hd1.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
      (hd2'.derivWithin (uniqueDiffWithinAt_Ici 0))
    change ConvexBody.mixedQuermassintegral 0 L' K =
      ConvexBody.mixedQuermassintegral 0 L (linearImage (Q : E (m + 1) →ₗ[ℝ] E (m + 1)) K)
    rw [hmv_eq, hmv_eq]
    exact mul_left_cancel₀ hn_pos.ne' heq_deriv
  rw [hV1, hfL _ (hasOriginInInterior_linearImage hK)]
  congr 1
  have hmp := measurePreserving_sphere_of_linearIsometryEquiv Q
  have hcomp := hmp.integral_comp (sphereHomeomorphOfLinearIsometryEquiv Q).measurableEmbedding
    (fun v : Sphere (m + 1) =>
      supportOnSphere (linearImage (Q : E (m + 1) →ₗ[ℝ] E (m + 1)) K) v * f_L v)
  rw [← hcomp]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  dsimp only
  congr 1
  rw [supportOnSphere, supportOnSphere, supportFn, supportFn]
  congr 1; ext t; simp only [Set.mem_image, coe_linearImage]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, (Q.inner_map_map x u.1).symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨Q x, ⟨x, hx, rfl⟩, Q.inner_map_map x u.1⟩

/-- **General Aleksandrov Monge–Ampère identity for gnomonic support functions**:
for `1 ≤ m`, any convex body `L ∈ 𝒦_o` in `E (m + 1)` with curvature function `f_L`, and any
orthogonal transformation `Q : E (m + 1) ≃ₗᵢ[ℝ] E (m + 1)`, the Aleksandrov Monge–Ampère measure
of `u_{L, Q}(y) = h_L(Q(y, 1))` on `E m` is
$$\mathrm{MA}_{u_{L, Q}} = (1 + \|y\|^2)^{-\frac{m+2}{2}} f_L\bigl(Q\,\mathrm{gnomonicSphere}(y)\bigr)\,dy.$$ -/
theorem mongeAmpereMeasure_gnomonicSupportFn_eq {m : ℕ} (hm : 1 ≤ m)
    {L : ConvexBody (E (m + 1))} (hL : HasOriginInInterior L)
    {f_L : PosContSphere (m + 1)}
    (hfL : (mixedVolumeContext (by omega : 2 ≤ m + 1)).HasCurvatureFn L f_L)
    (Q : E (m + 1) ≃ₗᵢ[ℝ] E (m + 1)) :
    TauCeti.mongeAmpereMeasure (volume : Measure (E m))
        (fun y : E m => (gnomonicSupportFn L Q y : EReal)) =
      (volume : Measure (E m)).withDensity (fun y =>
        ENNReal.ofReal ((1 + ‖y‖ ^ 2) ^ (-((m + 2 : ℝ) / 2)) *
          f_L (sphereHomeomorphOfLinearIsometryEquiv Q (gnomonicSphere y)))) := by
  -- First reduce to `Q = refl` by replacing `L` with `L' = Q⁻¹ L` and `f_L` with `f_L ∘ Q`.
  let L' : ConvexBody (E (m + 1)) := linearImage (Q.symm : E (m + 1) →ₗ[ℝ] E (m + 1)) L
  let f' : PosContSphere (m + 1) :=
    { toFun := fun u => f_L (sphereHomeomorphOfLinearIsometryEquiv Q u)
      continuous' := f_L.continuous.comp (sphereHomeomorphOfLinearIsometryEquiv Q).continuous
      pos' := fun u => f_L.pos _ }
  have hL'_int : HasOriginInInterior L' := hasOriginInInterior_linearImage hL
  have hfL' : (mixedVolumeContext (by omega : 2 ≤ m + 1)).HasCurvatureFn L' f' :=
    hasCurvatureFn_linearImage_orth hm hfL Q
  have hu_eq : gnomonicSupportFn L Q = gnomonicSupportFn L' (LinearIsometryEquiv.refl ℝ (E (m + 1))) :=
    funext fun y => gnomonicSupportFn_eq_linearImage L Q y
  rw [hu_eq]
  -- Now prove the identity for `L'` and `Q = refl`!
  let uL := gnomonicSupportFn L' (LinearIsometryEquiv.refl ℝ (E (m + 1)))
  let w : E m → ℝ := fun y => (1 + ‖y‖ ^ 2) ^ (-((m + 2 : ℝ) / 2)) * f' (gnomonicSphere y)
  have hw_cont : Continuous w :=
    ((continuous_const.add (continuous_norm.pow 2)).rpow_const fun y =>
      Or.inl (by positivity : (0 : ℝ) < 1 + ‖y‖ ^ 2).ne').mul
      (f'.continuous.comp (continuous_gnomonicSphere m))
  have hw_pos : ∀ y : E m, 0 < w y := fun y =>
    mul_pos (Real.rpow_pos_of_pos (by positivity) _) (f'.pos _)
  let μ : Measure (E m) := TauCeti.mongeAmpereMeasure volume (fun y : E m => (uL y : EReal))
  let ν : Measure (E m) := (volume : Measure (E m)).withDensity (fun y => ENNReal.ofReal (w y))
  change μ = ν
  -- Approximate `L'` by `C²_+` bodies `M k → L'` in Hausdorff distance.
  choose M hM_c2 hM_dist using fun k : ℕ =>
    ConvexBody.exists_isC2Plus_dist_lt L' (ε := 1 / ((k : ℝ) + 1)) (by positivity)
  have hM_lim : Tendsto M atTop (𝓝 L') := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun k hk => (hM_dist k).trans ?_⟩
    rw [div_lt_iff₀ (by positivity)]
    have hkN : (N : ℝ) ≤ k := Nat.cast_le.mpr hk
    have h1 : 1 / ε < (k : ℝ) + 1 := by linarith
    have := (div_lt_iff₀ hε).mp h1
    linarith
  have huM_lim : TendstoLocallyUniformlyOn
      (fun k => gnomonicSupportFn (M k) (LinearIsometryEquiv.refl ℝ (E (m + 1)))) uL atTop Set.univ := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
    intro K _ hK
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : E m)
    have hR_pos : 0 < Real.sqrt (1 + max 0 R ^ 2) := Real.sqrt_pos.mpr (by positivity)
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hM_lim (ε / Real.sqrt (1 + max 0 R ^ 2)) (div_pos hε hR_pos)
    refine eventually_atTop.mpr ⟨N, fun k hk y hy => ?_⟩
    rw [Real.dist_eq, abs_sub_comm]
    dsimp only [uL]
    rw [gnomonicSupportFn_eq_mul_supportOnSphere, gnomonicSupportFn_eq_mul_supportOnSphere, ← mul_sub,
      abs_mul, abs_of_pos (Real.sqrt_pos.mpr (by positivity))]
    have hyR : ‖y‖ ≤ max 0 R := (mem_closedBall_zero_iff.mp (hR hy)).trans (le_max_right _ _)
    have hsqrt_le : Real.sqrt (1 + ‖y‖ ^ 2) ≤ Real.sqrt (1 + max 0 R ^ 2) :=
      Real.sqrt_le_sqrt (by nlinarith [norm_nonneg y, le_max_left (0 : ℝ) R])
    have hd : |supportOnSphere (M k) (sphereHomeomorphOfLinearIsometryEquiv
        (LinearIsometryEquiv.refl ℝ (E (m + 1))) (gnomonicSphere y)) -
        supportOnSphere L' (sphereHomeomorphOfLinearIsometryEquiv
        (LinearIsometryEquiv.refl ℝ (E (m + 1))) (gnomonicSphere y))| < ε / Real.sqrt (1 + max 0 R ^ 2) :=
      (abs_supportOnSphere_sub_le_dist (M k) L' _).trans_lt (hN k hk)
    calc Real.sqrt (1 + ‖y‖ ^ 2) * |_|
        ≤ Real.sqrt (1 + max 0 R ^ 2) * |_| :=
          mul_le_mul_of_nonneg_right hsqrt_le (abs_nonneg _)
      _ < Real.sqrt (1 + max 0 R ^ 2) * (ε / Real.sqrt (1 + max 0 R ^ 2)) :=
          mul_lt_mul_of_pos_left hd hR_pos
      _ = ε := mul_div_cancel₀ ε hR_pos.ne'
  -- For any nonnegative `ψ ∈ C_c(E m)`, `∫ ψ d(MA_{u_{M k}}) → ∫ ψ dν`.
  have htest_lim : ∀ {ψ : E m → ℝ}, Continuous ψ → HasCompactSupport ψ → (∀ y, 0 ≤ ψ y) →
      Tendsto (fun k => ∫ y : E m, ψ y ∂(TauCeti.mongeAmpereMeasure volume
        (fun y : E m => (gnomonicSupportFn (M k) (LinearIsometryEquiv.refl ℝ (E (m + 1))) y : EReal))))
        atTop (𝓝 (∫ y : E m, ψ y ∂ν)) := by
    intro ψ hψ_cont hψ_supp hψ_nn
    let G : Sphere (m + 1) → ℝ := fun u =>
      if 0 < u.1 (Fin.last m) then ψ (gnomonicSphereInv u) * u.1 (Fin.last m) else 0
    have hG_cont : Continuous G := by
      obtain ⟨R, hR⟩ := hψ_supp.isBounded.subset_closedBall (0 : E m)
      refine continuous_iff_continuousAt.mpr fun u => ?_
      by_cases hu : 0 < u.1 (Fin.last m)
      · have hev : G =ᶠ[𝓝 u] fun v => ψ (gnomonicSphereInv v) * v.1 (Fin.last m) := by
          filter_upwards [(isOpen_upperHemisphere m).mem_nhds hu] with v hv
          exact ite_eq_left_iff.mpr fun h => (h hv).elim
        exact (((hψ_cont.comp_continuousOn (continuousOn_gnomonicSphereInv m)).mul
          (((PiLp.continuous_apply 2 _ (Fin.last m)).comp continuous_subtypeVal).continuousOn)).continuousAt
            ((isOpen_upperHemisphere m).mem_nhds hu)).congr hev.symm
      · let ε : ℝ := (2 * Real.sqrt (1 + R ^ 2))⁻¹
        have hε_pos : 0 < ε := by positivity
        have hev : G =ᶠ[𝓝 u] fun _ => (0 : ℝ) := by
          have hopen : IsOpen {v : Sphere (m + 1) | v.1 (Fin.last m) < ε} :=
            isOpen_lt ((PiLp.continuous_apply 2 _ (Fin.last m)).comp continuous_subtypeVal) continuous_const
          filter_upwards [hopen.mem_nhds (show u.1 (Fin.last m) < ε by linarith [not_lt.mp hu])] with v hv
          by_cases hvH : 0 < v.1 (Fin.last m)
          · dsimp only [G]; rw [ite_eq_left_iff.mpr fun h => (h hvH).elim]
            have hnorm_gt : R < ‖gnomonicSphereInv v‖ := by
              have hlast : v.1 (Fin.last m) = (Real.sqrt (1 + ‖gnomonicSphereInv v‖ ^ 2))⁻¹ := by
                have h1 := gnomonicSphere_apply_last (gnomonicSphereInv v)
                rwa [gnomonicSphere_gnomonicSphereInv hvH] at h1
              rw [hlast] at hv
              have hsqrt_gt : 2 * Real.sqrt (1 + R ^ 2) < Real.sqrt (1 + ‖gnomonicSphereInv v‖ ^ 2) := by
                rw [inv_lt_inv₀ (Real.sqrt_pos.mpr (by positivity)) (by positivity)] at hv; exact hv
              have hsq : (2 * Real.sqrt (1 + R ^ 2)) ^ 2 < (Real.sqrt (1 + ‖gnomonicSphereInv v‖ ^ 2)) ^ 2 :=
                sq_lt_sq' (by linarith [Real.sqrt_nonneg (1 + R ^ 2), Real.sqrt_nonneg (1 + ‖gnomonicSphereInv v‖ ^ 2)]) hsqrt_gt
              rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hsq
              nlinarith [norm_nonneg (gnomonicSphereInv v), sq_nonneg R]
            have hnot : gnomonicSphereInv v ∉ tsupport ψ := fun hm => by
              have := mem_closedBall_zero_iff.mp (hR hm); linarith
            rw [image_eq_zero_of_notMem_tsupport hnot, zero_mul]
          · dsimp only [G]; exact ite_eq_right_iff.mpr fun h => (hvH h).elim
        exact continuousAt_const.congr hev.symm
    have hRHS_eq : ∫ u : Sphere (m + 1), G u ∂(ConvexBody.areaMeasure m L') = ∫ y : E m, ψ y ∂ν := by
      have hareaL' := areaMeasure_eq_withDensity_of_hasCurvatureFn (by omega : 2 ≤ m + 1) hfL'
      rw [show (m + 1) - 1 = m from rfl] at hareaL'
      have hf'_meas : Measurable (fun u : Sphere (m + 1) => ENNReal.ofReal (f' u)) :=
        ENNReal.measurable_ofReal.comp f'.continuous.measurable
      rw [hareaL', integral_withDensity_eq_integral_toReal_smul hf'_meas
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      have h1 : ∫ u : Sphere (m + 1), (ENNReal.ofReal (f' u)).toReal • G u ∂(sphereMeasure (m + 1)) =
          ∫ u in upperHemisphere m, G u * f' u ∂(sphereMeasure (m + 1)) := by
        rw [← integral_indicator (isOpen_upperHemisphere m).measurableSet]
        refine integral_congr_ae (Eventually.of_forall fun u => ?_)
        dsimp only
        rw [ENNReal.toReal_ofReal (f'.pos u).le, smul_eq_mul]
        by_cases hu : u ∈ upperHemisphere m
        · rw [Set.indicator_of_mem hu, mul_comm]
        · rw [Set.indicator_of_notMem hu]; dsimp only [G]
          rw [ite_eq_right_iff.mpr fun h => ((show ¬ 0 < u.1 (Fin.last m) from hu) h).elim, mul_zero]
      have hw_meas' : Measurable (fun y : E m => ENNReal.ofReal (w y)) :=
        ENNReal.measurable_ofReal.comp hw_cont.measurable
      rw [h1, integral_gnomonicSphere_eq (f := fun u => G u * f' u)
          (hG_cont.mul f'.continuous).aestronglyMeasurable,
        integral_withDensity_eq_integral_toReal_smul hw_meas'
          (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (hw_pos y).le, smul_eq_mul]
      dsimp only [G]
      rw [ite_eq_left_iff.mpr fun h => (h (show 0 < (gnomonicSphere y).1 (Fin.last m) from
        gnomonicSphere_mem_upperHemisphere y)).elim,
        gnomonicSphereInv_gnomonicSphere, gnomonicSphere_apply_last]
      dsimp only [w]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity)]
      have hexp : (1 + ‖y‖ ^ 2) ^ (-((m + 2 : ℝ) / 2)) =
          (1 + ‖y‖ ^ 2) ^ (-(1 / 2 : ℝ)) * (1 + ‖y‖ ^ 2) ^ (-((m + 1 : ℝ) / 2)) := by
        rw [← Real.rpow_add (by positivity : (0 : ℝ) < 1 + ‖y‖ ^ 2)]; congr 1; ring
      rw [hexp]; ring
    have hlim := tendsto_integral_areaMeasure (n := m + 1) hG_cont hM_lim
    rw [show (m + 1) - 1 = m from rfl, hRHS_eq] at hlim
    refine hlim.congr fun k => (integral_mongeAmpere_gnomonic_of_isC2Plus (hM_c2 k) hψ_cont hψ_supp).symm
  -- Compare `μ` and `ν` on all open sets via Urysohn bumps + `limsup`/`liminf` weak convergence.
  have hμ_ite : μ = TauCeti.mongeAmpereMeasure (volume : Measure (E m))
      (fun y => if y ∈ (Set.univ : Set (E m)) then (uL y : EReal) else ⊤) := by
    simp [μ]
  have hM_ite : ∀ k, TauCeti.mongeAmpereMeasure (volume : Measure (E m))
      (fun y : E m => (gnomonicSupportFn (M k) (LinearIsometryEquiv.refl ℝ (E (m + 1))) y : EReal)) =
      TauCeti.mongeAmpereMeasure (volume : Measure (E m))
      (fun y => if y ∈ (Set.univ : Set (E m)) then
        (gnomonicSupportFn (M k) (LinearIsometryEquiv.refl ℝ (E (m + 1))) y : EReal) else ⊤) := by
    intro k; simp
  have hMA_fin : ∀ (A : ConvexBody (E (m + 1))) (K : Set (E m)), IsCompact K →
      TauCeti.mongeAmpereMeasure (volume : Measure (E m))
        (fun y : E m => (gnomonicSupportFn A (LinearIsometryEquiv.refl ℝ (E (m + 1))) y : EReal)) K < ⊤ := by
    intro A K hK
    have hite : (fun y : E m => (gnomonicSupportFn A (LinearIsometryEquiv.refl ℝ (E (m + 1))) y : EReal)) =
        (fun y : E m => if y ∈ (Set.univ : Set (E m)) then
          (gnomonicSupportFn A (LinearIsometryEquiv.refl ℝ (E (m + 1))) y : EReal) else ⊤) := by
      funext y; simp
    rw [hite]
    refine TauCeti.mongeAmpereMeasure_lt_top volume
      (TauCeti.convexOn_iff_convex_epigraph_ite.1 (convexOn_gnomonicSupportFn A _))
      TauCeti.ite_ne_bot Measure.AbsolutelyContinuous.rfl hK ?_
    have hdom : {x : E m | (if x ∈ (Set.univ : Set (E m)) then
        (gnomonicSupportFn A (LinearIsometryEquiv.refl ℝ (E (m + 1))) x : EReal) else ⊤) ≠ ⊤} = Set.univ := by
      ext y; simp
    rw [hdom, interior_univ]; exact subset_univ _
  have hμ_fin_compact : ∀ K : Set (E m), IsCompact K → μ K < ⊤ := fun K hK => hMA_fin L' K hK
  have hmem_cthick : ∀ {S : Set (E m)}, S.Nonempty → ∀ {r : ℝ}, 0 ≤ r → ∀ x : E m,
      x ∈ Metric.cthickening r S ↔ Metric.infDist x S ≤ r := fun {_} hSne {_} hr x => by
    rw [Metric.mem_cthickening_iff, Metric.infDist]
    have hne : Metric.infEDist x _ ≠ ⊤ := Metric.infEDist_ne_top hSne
    constructor
    · intro h; exact ENNReal.toReal_le_of_le_ofReal hr h
    · intro h
      have := ENNReal.ofReal_le_ofReal h
      rwa [ENNReal.ofReal_toReal hne] at this
  have hν_fin_compact : ∀ K : Set (E m), IsCompact K → ν K < ⊤ := fun K hK => by
    rw [withDensity_apply _ hK.measurableSet]
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hw_cont.continuousOn
    calc ∫⁻ y in K, ENNReal.ofReal (w y) ∂volume
        ≤ ∫⁻ _ in K, ENNReal.ofReal (max 0 B) ∂volume :=
          setLIntegral_mono' hK.measurableSet fun y hy =>
            ENNReal.ofReal_le_ofReal ((le_abs_self (w y)).trans ((hB y hy).trans (le_max_right 0 B)))
      _ = ENNReal.ofReal (max 0 B) * volume K := setLIntegral_const _ _
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top
  -- Inequality 1: `μ U ≤ ν U` for every open `U`.
  have hμ_le_ν_compact : ∀ K : Set (E m), IsCompact K → ∀ U : Set (E m), IsOpen U → K ⊆ U →
      μ K ≤ ν U := by
    intro K hK U hU hKU
    by_cases hKne : K.Nonempty
    · obtain ⟨δ, hδ, hδ_sub⟩ := hK.exists_cthickening_subset_open hU hKU
      -- Take open `W = thickening (δ / 2) K`, compact `cl W ⊆ cthickening (δ / 2) K ⊆ U`, and bump `ψ = distBump (cthickening (δ / 2) K) (δ / 2)`.
      let K₁ : Set (E m) := Metric.cthickening (δ / 2) K
      have hK₁_comp : IsCompact K₁ := hK.cthickening
      have hK₁_ne : K₁.Nonempty := hKne.mono (Metric.self_subset_cthickening K)
      let W : Set (E m) := Metric.thickening (δ / 2) K
      have hW_open : IsOpen W := Metric.isOpen_thickening
      have hKW : K ⊆ W := Metric.self_subset_thickening (half_pos hδ) K
      have hWK₁ : W ⊆ K₁ := Metric.thickening_subset_cthickening _ _
      let ψ : E m → ℝ := distBump K₁ (δ / 2)
      have hψ_cont : Continuous ψ := continuous_distBump K₁ (δ / 2)
      have hψ_supp : HasCompactSupport ψ := by
        obtain ⟨R, hR⟩ := hK₁_comp.isBounded.subset_closedBall (0 : E m)
        refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E m) (R + δ / 2)) ?_
        intro x hx; by_contra hnot; rw [mem_closedBall_zero_iff, not_le] at hnot
        have hge : δ / 2 ≤ Metric.infDist x K₁ := by
          rw [Metric.le_infDist hK₁_ne]; intro y hy
          have hyR : ‖y‖ ≤ R := mem_closedBall_zero_iff.mp (hR hy)
          have htri : ‖x‖ ≤ dist x y + ‖y‖ := by simpa [dist_eq_norm] using norm_le_norm_sub_add x y
          linarith
        exact Function.mem_support.mp hx (distBump_eq_zero_of_ge (half_pos hδ) hge)
      have hψ_nn : ∀ y, 0 ≤ ψ y := fun y => (distBump_mem_Icc K₁ (half_pos hδ) y).1
      have hψ_le1 : ∀ y, ψ y ≤ 1 := fun y => (distBump_mem_Icc K₁ (half_pos hδ) y).2
      have hψ_supp_U : ∀ y, y ∉ U → ψ y = 0 := fun y hyU => by
        refine distBump_eq_zero_of_ge (half_pos hδ) ?_
        rw [Metric.le_infDist hK₁_ne]
        intro z hz
        by_contra hlt; push Not at hlt
        have hzd : Metric.infDist z K ≤ δ / 2 := (hmem_cthick hKne (half_pos hδ).le z).mp hz
        obtain ⟨p, hpK, hpdist⟩ := hK.exists_infDist_eq_dist hKne z
        have hyd : Metric.infDist y K ≤ δ := by
          calc Metric.infDist y K ≤ dist y p := Metric.infDist_le_dist_of_mem hpK
            _ ≤ dist y z + dist z p := dist_triangle y z p
            _ = dist y z + Metric.infDist z K := by rw [← hpdist]
            _ ≤ δ / 2 + δ / 2 := by linarith
            _ = δ := by ring
        exact hyU (hδ_sub ((hmem_cthick hKne hδ.le y).mpr hyd))
      -- `μ K ≤ μ W ≤ liminf MA_{M k}(W) ≤ liminf ∫ ψ d(MA_{M k}) = ∫ ψ dν ≤ ν U`!
      have hliminf := TauCeti.mongeAmpereMeasure_le_liminf volume Measure.AbsolutelyContinuous.rfl
        isOpen_univ (Eventually.of_forall fun k => convexOn_gnomonicSupportFn (M k) _) huM_lim hW_open (subset_univ _)
      rw [← hμ_ite] at hliminf
      have hMA_le_int : ∀ k, TauCeti.mongeAmpereMeasure volume
          (fun y => if y ∈ (Set.univ : Set (E m)) then
            (gnomonicSupportFn (M k) (LinearIsometryEquiv.refl ℝ (E (m + 1))) y : EReal) else ⊤) W ≤
          ENNReal.ofReal (∫ y : E m, ψ y ∂(TauCeti.mongeAmpereMeasure volume
            (fun y : E m => (gnomonicSupportFn (M k) (LinearIsometryEquiv.refl ℝ (E (m + 1))) y : EReal)))) := by
        intro k
        let μk := TauCeti.mongeAmpereMeasure volume
          (fun y : E m => (gnomonicSupportFn (M k) (LinearIsometryEquiv.refl ℝ (E (m + 1))) y : EReal))
        rw [← hM_ite k]
        have hμk_loc : IsFiniteMeasureOnCompacts μk := ⟨fun C hC => hMA_fin (M k) C hC⟩
        have hint : Integrable ψ μk := hψ_cont.integrable_of_hasCompactSupport hψ_supp
        rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hψ_nn)]
        calc μk W = ∫⁻ _ in W, (1 : ℝ≥0∞) ∂μk := by simp
          _ ≤ ∫⁻ y in W, ENNReal.ofReal (ψ y) ∂μk :=
              setLIntegral_mono' hW_open.measurableSet fun y hy => by
                dsimp only [ψ]; rw [distBump_eq_one_of_mem (hWK₁ hy), ENNReal.ofReal_one]
          _ ≤ ∫⁻ y, ENNReal.ofReal (ψ y) ∂μk := setLIntegral_le_lintegral W _
      have hlim_ofReal : Tendsto (fun k => ENNReal.ofReal (∫ y : E m, ψ y ∂(TauCeti.mongeAmpereMeasure volume
          (fun y : E m => (gnomonicSupportFn (M k) (LinearIsometryEquiv.refl ℝ (E (m + 1))) y : EReal)))))
          atTop (𝓝 (ENNReal.ofReal (∫ y : E m, ψ y ∂ν))) :=
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp (htest_lim hψ_cont hψ_supp hψ_nn)
      have hν_loc : IsFiniteMeasureOnCompacts ν := ⟨hν_fin_compact⟩
      have hν_int : ENNReal.ofReal (∫ y : E m, ψ y ∂ν) ≤ ν U := by
        rw [ofReal_integral_eq_lintegral_ofReal (hψ_cont.integrable_of_hasCompactSupport hψ_supp)
          (Eventually.of_forall hψ_nn)]
        calc ∫⁻ y, ENNReal.ofReal (ψ y) ∂ν
            = ∫⁻ y in U, ENNReal.ofReal (ψ y) ∂ν := by
              rw [← lintegral_indicator hU.measurableSet]
              refine lintegral_congr fun y => ?_
              by_cases hy : y ∈ U
              · rw [Set.indicator_of_mem hy]
              · rw [Set.indicator_of_notMem hy, hψ_supp_U y hy, ENNReal.ofReal_zero]
          _ ≤ ∫⁻ _ in U, (1 : ℝ≥0∞) ∂ν :=
              setLIntegral_mono' hU.measurableSet fun y _ => by
                rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (hψ_le1 y)
          _ = ν U := by simp
      calc μ K ≤ μ W := measure_mono hKW
        _ ≤ liminf (fun k => TauCeti.mongeAmpereMeasure volume
              (fun y => if y ∈ (Set.univ : Set (E m)) then
                (gnomonicSupportFn (M k) (LinearIsometryEquiv.refl ℝ (E (m + 1))) y : EReal) else ⊤) W) atTop := hliminf
        _ ≤ liminf (fun k => ENNReal.ofReal (∫ y : E m, ψ y ∂(TauCeti.mongeAmpereMeasure volume
              (fun y : E m => (gnomonicSupportFn (M k) (LinearIsometryEquiv.refl ℝ (E (m + 1))) y : EReal))))) atTop :=
            liminf_le_liminf (Eventually.of_forall hMA_le_int)
        _ = ENNReal.ofReal (∫ y : E m, ψ y ∂ν) := hlim_ofReal.liminf_eq
        _ ≤ ν U := hν_int
    · rw [Set.not_nonempty_iff_eq_empty.mp hKne, measure_empty]; exact zero_le
  -- Inequality 2: `ν K ≤ μ U` for every compact `K ⊆ U` (open `U`).
  have hν_le_μ_compact : ∀ K : Set (E m), IsCompact K → ∀ U : Set (E m), IsOpen U → K ⊆ U →
      ν K ≤ μ U := by
    intro K hK U hU hKU
    by_cases hKne : K.Nonempty
    · obtain ⟨δ, hδ, hδ_sub⟩ := hK.exists_cthickening_subset_open hU hKU
      let K₁ : Set (E m) := Metric.cthickening (δ / 2) K
      have hK₁_comp : IsCompact K₁ := hK.cthickening
      let ψ : E m → ℝ := distBump K (δ / 2)
      have hψ_cont : Continuous ψ := continuous_distBump K (δ / 2)
      have hψ_supp : HasCompactSupport ψ := by
        obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : E m)
        refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E m) (R + δ / 2)) ?_
        intro x hx; by_contra hnot; rw [mem_closedBall_zero_iff, not_le] at hnot
        have hge : δ / 2 ≤ Metric.infDist x K := by
          rw [Metric.le_infDist hKne]; intro y hy
          have hyR : ‖y‖ ≤ R := mem_closedBall_zero_iff.mp (hR hy)
          have htri : ‖x‖ ≤ dist x y + ‖y‖ := by simpa [dist_eq_norm] using norm_le_norm_sub_add x y
          linarith
        exact Function.mem_support.mp hx (distBump_eq_zero_of_ge (half_pos hδ) hge)
      have hψ_nn : ∀ y, 0 ≤ ψ y := fun y => (distBump_mem_Icc K (half_pos hδ) y).1
      have hψ_le1 : ∀ y, ψ y ≤ 1 := fun y => (distBump_mem_Icc K (half_pos hδ) y).2
      have hψ_supp_K₁ : ∀ y, y ∉ K₁ → ψ y = 0 := fun y hy => by
        refine distBump_eq_zero_of_ge (half_pos hδ) ?_
        exact le_of_not_ge fun hle => hy ((hmem_cthick hKne (half_pos hδ).le y).mpr hle)
      have hν_loc : IsFiniteMeasureOnCompacts ν := ⟨hν_fin_compact⟩
      have hν_le_int : ν K ≤ ENNReal.ofReal (∫ y : E m, ψ y ∂ν) := by
        rw [ofReal_integral_eq_lintegral_ofReal (hψ_cont.integrable_of_hasCompactSupport hψ_supp)
          (Eventually.of_forall hψ_nn)]
        calc ν K = ∫⁻ _ in K, (1 : ℝ≥0∞) ∂ν := by simp
          _ ≤ ∫⁻ y in K, ENNReal.ofReal (ψ y) ∂ν :=
              setLIntegral_mono' hK.measurableSet fun y hy => by
                dsimp only [ψ]; rw [distBump_eq_one_of_mem hy, ENNReal.ofReal_one]
          _ ≤ ∫⁻ y, ENNReal.ofReal (ψ y) ∂ν := setLIntegral_le_lintegral K _
      have hint_le_MA : ∀ k, ENNReal.ofReal (∫ y : E m, ψ y ∂(TauCeti.mongeAmpereMeasure volume
          (fun y : E m => (gnomonicSupportFn (M k) (LinearIsometryEquiv.refl ℝ (E (m + 1))) y : EReal)))) ≤
          TauCeti.mongeAmpereMeasure volume
          (fun y => if y ∈ (Set.univ : Set (E m)) then
            (gnomonicSupportFn (M k) (LinearIsometryEquiv.refl ℝ (E (m + 1))) y : EReal) else ⊤) K₁ := by
        intro k
        let μk := TauCeti.mongeAmpereMeasure volume
          (fun y : E m => (gnomonicSupportFn (M k) (LinearIsometryEquiv.refl ℝ (E (m + 1))) y : EReal))
        rw [← hM_ite k]
        have hμk_loc : IsFiniteMeasureOnCompacts μk := ⟨fun C hC => hMA_fin (M k) C hC⟩
        rw [ofReal_integral_eq_lintegral_ofReal (hψ_cont.integrable_of_hasCompactSupport hψ_supp)
          (Eventually.of_forall hψ_nn)]
        calc ∫⁻ y, ENNReal.ofReal (ψ y) ∂μk
            = ∫⁻ y in K₁, ENNReal.ofReal (ψ y) ∂μk := by
              rw [← lintegral_indicator hK₁_comp.measurableSet]
              refine lintegral_congr fun y => ?_
              by_cases hy : y ∈ K₁
              · rw [Set.indicator_of_mem hy]
              · rw [Set.indicator_of_notMem hy, hψ_supp_K₁ y hy, ENNReal.ofReal_zero]
          _ ≤ ∫⁻ _ in K₁, (1 : ℝ≥0∞) ∂μk :=
              setLIntegral_mono' hK₁_comp.measurableSet fun y _ => by
                rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (hψ_le1 y)
          _ = μk K₁ := by simp
      have hlimsup := TauCeti.limsup_mongeAmpereMeasure_le volume Measure.AbsolutelyContinuous.rfl
        isOpen_univ (Eventually.of_forall fun k => convexOn_gnomonicSupportFn (M k) _) huM_lim
        hK₁_comp (subset_univ _)
      rw [← hμ_ite] at hlimsup
      have hlim_ofReal : Tendsto (fun k => ENNReal.ofReal (∫ y : E m, ψ y ∂(TauCeti.mongeAmpereMeasure volume
          (fun y : E m => (gnomonicSupportFn (M k) (LinearIsometryEquiv.refl ℝ (E (m + 1))) y : EReal)))))
          atTop (𝓝 (ENNReal.ofReal (∫ y : E m, ψ y ∂ν))) :=
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp (htest_lim hψ_cont hψ_supp hψ_nn)
      have hK₁_sub_U : K₁ ⊆ U := (Metric.cthickening_mono (half_le_self hδ.le) K).trans hδ_sub
      calc ν K ≤ ENNReal.ofReal (∫ y : E m, ψ y ∂ν) := hν_le_int
        _ = limsup (fun k => ENNReal.ofReal (∫ y : E m, ψ y ∂(TauCeti.mongeAmpereMeasure volume
              (fun y : E m => (gnomonicSupportFn (M k) (LinearIsometryEquiv.refl ℝ (E (m + 1))) y : EReal))))) atTop :=
            hlim_ofReal.limsup_eq.symm
        _ ≤ limsup (fun k => TauCeti.mongeAmpereMeasure volume
              (fun y => if y ∈ (Set.univ : Set (E m)) then
                (gnomonicSupportFn (M k) (LinearIsometryEquiv.refl ℝ (E (m + 1))) y : EReal) else ⊤) K₁) atTop :=
            limsup_le_limsup (Eventually.of_forall hint_le_MA)
        _ ≤ μ K₁ := hlimsup
        _ ≤ μ U := measure_mono hK₁_sub_U
    · rw [Set.not_nonempty_iff_eq_empty.mp hKne, measure_empty]; exact zero_le
  -- Exhaust any open set `U` by compact subsets to conclude `μ U = ν U` for every open `U`.
  have hopen_eq : ∀ U : Set (E m), IsOpen U → μ U = ν U := fun U hU => by
    by_cases hUuniv : U = Set.univ
    · subst hUuniv
      let Kseq : ℕ → Set (E m) := fun k => Metric.closedBall (0 : E m) k
      have hK_mono : Monotone Kseq := fun a b hab =>
        Metric.closedBall_subset_closedBall (Nat.cast_le.mpr hab)
      have hUnion : ⋃ k, Kseq k = Set.univ := by
        ext y; simp only [Set.mem_iUnion, Set.mem_univ, iff_true, Kseq, mem_closedBall_zero_iff]
        exact exists_nat_ge ‖y‖
      have hμ_le : μ Set.univ ≤ ν Set.univ := by
        conv_lhs => rw [← hUnion]
        rw [hK_mono.measure_iUnion]
        exact iSup_le fun k => hμ_le_ν_compact (Kseq k) (isCompact_closedBall 0 k) Set.univ isOpen_univ (subset_univ _)
      have hν_le : ν Set.univ ≤ μ Set.univ := by
        conv_lhs => rw [← hUnion]
        rw [hK_mono.measure_iUnion]
        exact iSup_le fun k => hν_le_μ_compact (Kseq k) (isCompact_closedBall 0 k) Set.univ isOpen_univ (subset_univ _)
      exact le_antisymm hμ_le hν_le
    · have hne : Uᶜ.Nonempty := Set.nonempty_compl.mpr hUuniv
      let Kseq : ℕ → Set (E m) := fun k =>
        Metric.closedBall (0 : E m) k ∩ {y | (1 : ℝ) / ((k : ℝ) + 1) ≤ Metric.infDist y Uᶜ}
      have hK_mono : Monotone Kseq := fun a b hab => Set.inter_subset_inter
        (Metric.closedBall_subset_closedBall (Nat.cast_le.mpr hab))
        fun y hy => le_trans (one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (a : ℝ) + 1)
          (by have : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab; linarith)) hy
      have hK_comp : ∀ k, IsCompact (Kseq k) := fun k =>
        (isCompact_closedBall (0 : E m) k).inter_right
          (isClosed_le continuous_const (Metric.continuous_infDist_pt Uᶜ))
      have hK_sub : ∀ k, Kseq k ⊆ U := fun k y hy => by
        by_contra hyU
        have h0 : Metric.infDist y Uᶜ = 0 := Metric.infDist_zero_of_mem hyU
        have : (1 : ℝ) / ((k : ℝ) + 1) ≤ 0 := h0 ▸ hy.2
        linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
      have hUnion : ⋃ k, Kseq k = U := by
        refine Set.Subset.antisymm (Set.iUnion_subset hK_sub) fun y hy => ?_
        obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hU y hy
        have hinf_ge : r ≤ Metric.infDist y Uᶜ := by
          rw [Metric.le_infDist hne]; intro z hz
          by_contra hlt; push Not at hlt
          exact hz (hrU (by rwa [Metric.mem_ball, dist_comm]))
        obtain ⟨N₁, hN₁⟩ := exists_nat_ge ‖y‖
        obtain ⟨N₂, hN₂⟩ := exists_nat_gt (1 / r)
        refine Set.mem_iUnion.mpr ⟨max N₁ N₂, ?_, ?_⟩
        · rw [mem_closedBall_zero_iff]; exact hN₁.trans (Nat.cast_le.mpr (le_max_left _ _))
        · have : (1 : ℝ) / ((max N₁ N₂ : ℕ) + 1 : ℝ) ≤ r := by
            rw [div_le_iff₀ (by positivity)]
            have h1 : 1 / r < (N₂ : ℝ) := hN₂
            have h2 : (N₂ : ℝ) ≤ (max N₁ N₂ : ℕ) := Nat.cast_le.mpr (le_max_right _ _)
            have h3 : 1 < r * (N₂ : ℝ) := by rwa [div_lt_iff₀ hr, mul_comm] at h1
            nlinarith
          exact this.trans hinf_ge
      have hμ_le : μ U ≤ ν U := by
        conv_lhs => rw [← hUnion]
        rw [hK_mono.measure_iUnion]
        exact iSup_le fun k => hμ_le_ν_compact (Kseq k) (hK_comp k) U hU (hK_sub k)
      have hν_le : ν U ≤ μ U := by
        conv_lhs => rw [← hUnion]
        rw [hK_mono.measure_iUnion]
        exact iSup_le fun k => hν_le_μ_compact (Kseq k) (hK_comp k) U hU (hK_sub k)
      exact le_antisymm hμ_le hν_le
  -- Both `μ` and `ν` are locally finite Borel measures agreeing on all open sets, hence equal!
  have hμ_loc : IsFiniteMeasureOnCompacts μ := ⟨hμ_fin_compact⟩
  have hν_loc : IsFiniteMeasureOnCompacts ν := ⟨hν_fin_compact⟩
  exact Measure.ext_of_generateFrom_of_iUnion (m0 := (inferInstance : MeasurableSpace (E m)))
    {U : Set (E m) | IsOpen U}
    (fun k => Metric.ball (0 : E m) k)
    (by rw [BorelSpace.measurable_eq (α := E m)]; rfl)
    (fun U hU V hV _ => show IsOpen (U ∩ V) from hU.inter hV)
    (by ext y; simp only [Set.mem_iUnion, Set.mem_univ, iff_true, mem_ball_zero_iff]; exact exists_nat_gt ‖y‖)
    (fun k => show IsOpen (Metric.ball (0 : E m) k) from Metric.isOpen_ball)
    (fun k => ((measure_mono Metric.ball_subset_closedBall).trans_lt (hμ_fin_compact _ (isCompact_closedBall 0 k))).ne)
    (fun U hU => hopen_eq U hU)

/-- **`L_p` Minkowski specialization of the gnomonic Monge–Ampère equation**:
if `L ∈ 𝒦_o` (`1 ≤ m`) has curvature function `f_L` solving `h_L^{1-p} f_L = c > 0`, then
`u(y) = h_L(Q(y, 1))` solves `MA_u = c * (1 + ‖y‖²)^{-(m+1+p)/2} * u(y)^{p-1} dy`. -/
theorem mongeAmpereMeasure_gnomonicSupportFn_lp {m : ℕ} (hm : 1 ≤ m)
    {L : ConvexBody (E (m + 1))} (hL : HasOriginInInterior L)
    {f_L : PosContSphere (m + 1)} {p c : ℝ}
    (hfL : (mixedVolumeContext (by omega : 2 ≤ m + 1)).HasCurvatureFn L f_L)
    (hsol : ∀ u : Sphere (m + 1), (supportOnSphere L u) ^ (1 - p) * f_L u = c)
    (Q : E (m + 1) ≃ₗᵢ[ℝ] E (m + 1)) :
    TauCeti.mongeAmpereMeasure (volume : Measure (E m))
        (fun y : E m => (gnomonicSupportFn L Q y : EReal)) =
      (volume : Measure (E m)).withDensity (fun y =>
        ENNReal.ofReal (c * (1 + ‖y‖ ^ 2) ^ (-((m + 1 + p : ℝ) / 2)) *
          (gnomonicSupportFn L Q y) ^ (p - 1))) := by
  rw [mongeAmpereMeasure_gnomonicSupportFn_eq hm hL hfL Q]
  refine withDensity_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  congr 1
  set v : Sphere (m + 1) := sphereHomeomorphOfLinearIsometryEquiv Q (gnomonicSphere y)
  have hv_pos : 0 < supportOnSphere L v := supportOnSphere_pos_of_hasOriginInInterior hL v
  have hf_eq : f_L v = c * (supportOnSphere L v) ^ (p - 1) := by
    have h1 := hsol v
    have hpow : (supportOnSphere L v) ^ (1 - p) * (supportOnSphere L v) ^ (p - 1) = 1 := by
      rw [← Real.rpow_add hv_pos, show (1 - p) + (p - 1) = 0 by ring, Real.rpow_zero]
    calc f_L v = ((supportOnSphere L v) ^ (p - 1) * (supportOnSphere L v) ^ (1 - p)) * f_L v := by
          rw [mul_comm ((supportOnSphere L v) ^ (p - 1)), hpow, one_mul]
      _ = (supportOnSphere L v) ^ (p - 1) * ((supportOnSphere L v) ^ (1 - p) * f_L v) := by ring
      _ = c * (supportOnSphere L v) ^ (p - 1) := by rw [h1, mul_comm]
  rw [hf_eq, gnomonicSupportFn_eq_mul_supportOnSphere L Q y,
    Real.mul_rpow (Real.sqrt_nonneg _) hv_pos.le, Real.sqrt_eq_rpow,
    ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 1 + ‖y‖ ^ 2)]
  have hexp : (1 + ‖y‖ ^ 2) ^ (-((m + 2 : ℝ) / 2)) =
      (1 + ‖y‖ ^ 2) ^ (-((m + 1 + p : ℝ) / 2)) * (1 + ‖y‖ ^ 2) ^ ((1 / 2 : ℝ) * (p - 1)) := by
    rw [← Real.rpow_add (by positivity : (0 : ℝ) < 1 + ‖y‖ ^ 2)]
    congr 1; ring
  rw [hexp]; ring

end

end CurvatureImageIterations
