/-
Adapted from M. N. Ivaki's Lean formalization of Iterations of curvature images,
PDE/GnomonicMongeAmpere, CaffarelliStrictConvex and BCDPlanar.
https://github.com/mohammadivaki/curvature-image-iterations/tree/227beb432bfb0c299e064e6afa2874f45d234097/CurvatureImageIterations
-/
module

public import UnifiedFlow.RigidityBCDSupport
public import PaperLib.Geometry.Convex.MixedVolume.SmoothSupport
public import PaperLib.Geometry.Convex.MixedVolume.MixedAreaMeasure

/-! # The support function in a gnomonic chart -/

@[expose] public section
noncomputable section

open scoped RealInnerProductSpace Pointwise Topology NNReal ContDiff Gradient Classical
open Set Metric Filter InnerProductSpace MeasureTheory

namespace UnifiedFlow.Rigidity.BCD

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

lemma gnomonicSupportFn_pos_of_hasOriginInInterior {m : ℕ} {L : ConvexBody (E (m + 1))}
    (hL : HasOriginInInterior L) (Q : E (m + 1) ≃ₗᵢ[ℝ] E (m + 1)) (y : E m) :
    0 < gnomonicSupportFn L Q y := by
  rw [gnomonicSupportFn_eq_mul_supportOnSphere]
  exact mul_pos (Real.sqrt_pos.mpr (by positivity))
    (supportOnSphere_pos_of_hasOriginInInterior hL _)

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

/-! ### Householder orthogonal map sending `northPoleVec m` to any unit vector -/

/-- Householder orthogonal reflection across the hyperplane orthogonal to `w ≠ 0`. -/
private def householderReflect {n : ℕ} {w : E n} (hw : w ≠ 0) : E n ≃ₗᵢ[ℝ] E n := by
  have hw2 : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
  let f : E n →ₗ[ℝ] E n :=
    LinearMap.id - ((2 / ‖w‖ ^ 2 : ℝ) • (LinearMap.toSpanSingleton ℝ (E n) w).comp (innerSL ℝ w).toLinearMap)
  have hf_apply : ∀ x : E n, f x = x - (2 * ⟪w, x⟫ / ‖w‖ ^ 2) • w := fun x => by
    simp only [f, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      ContinuousLinearMap.coe_coe, innerSL_apply_apply, LinearMap.toSpanSingleton_apply, smul_smul,
      div_mul_eq_mul_div]
  have hf_inv : ∀ x : E n, f (f x) = x := fun x => by
    rw [hf_apply, hf_apply, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    have hcoeff : 2 * (⟪w, x⟫ - 2 * ⟪w, x⟫ / ‖w‖ ^ 2 * ‖w‖ ^ 2) / ‖w‖ ^ 2 = -(2 * ⟪w, x⟫ / ‖w‖ ^ 2) := by
      field_simp [hw2]; ring
    rw [hcoeff, neg_smul, sub_neg_eq_add, sub_add_cancel]
  have hf_norm : ∀ x : E n, ‖f x‖ = ‖x‖ := fun x => by
    have hsq : ‖f x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [hf_apply, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        real_inner_smul_right, real_inner_comm x w]
      field_simp [hw2]; ring
    nlinarith [norm_nonneg (f x), norm_nonneg x]
  exact
    { toLinearEquiv := LinearEquiv.ofInvolutive f hf_inv
      norm_map' := hf_norm }

private lemma householderReflect_apply {n : ℕ} {w : E n} (hw : w ≠ 0) (x : E n) :
    householderReflect hw x = x - (2 * ⟪w, x⟫ / ‖w‖ ^ 2) • w := by
  change ((LinearMap.id - ((2 / ‖w‖ ^ 2 : ℝ) •
    (LinearMap.toSpanSingleton ℝ (E n) w).comp (innerSL ℝ w).toLinearMap) : E n →ₗ[ℝ] E n)) x = _
  simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    ContinuousLinearMap.coe_coe, innerSL_apply_apply, LinearMap.toSpanSingleton_apply, smul_smul,
    div_mul_eq_mul_div]

/-- For any unit vector `e ∈ E (m + 1)`, there exists an orthogonal transformation `Q` sending
`northPoleVec m` to `e`. -/
lemma exists_orth_map_northPole {m : ℕ} {e : E (m + 1)} (he : ‖e‖ = 1) :
    ∃ Q : E (m + 1) ≃ₗᵢ[ℝ] E (m + 1), Q (northPoleVec m) = e := by
  by_cases h : e = northPoleVec m
  · exact ⟨LinearIsometryEquiv.refl ℝ (E (m + 1)), by simp [h]⟩
  · have hw : e - northPoleVec m ≠ 0 := sub_ne_zero.mpr h
    refine ⟨householderReflect hw, ?_⟩
    set w := e - northPoleVec m
    have hw2 : ‖w‖ ^ 2 = 2 - 2 * ⟪northPoleVec m, e⟫ := by
      dsimp only [w]
      rw [norm_sub_sq_real, he, norm_northPoleVec, real_inner_comm e]
      ring
    have hin : ⟪w, northPoleVec m⟫ = ⟪northPoleVec m, e⟫ - 1 := by
      dsimp only [w]
      rw [inner_sub_left, real_inner_comm e, real_inner_self_eq_norm_sq, norm_northPoleVec]; ring
    have hw2_ne : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
    have h1ne : 1 - ⟪northPoleVec m, e⟫ ≠ 0 := by
      intro h0; apply hw2_ne; rw [hw2]; linarith
    have hcoeff : 2 * ⟪w, northPoleVec m⟫ / ‖w‖ ^ 2 = -1 := by
      rw [hin, hw2]
      have : 2 - 2 * ⟪northPoleVec m, e⟫ = 2 * (1 - ⟪northPoleVec m, e⟫) := by ring
      rw [this]; field_simp [h1ne]; ring
    rw [householderReflect_apply, hcoeff, neg_one_smul, sub_neg_eq_add]
    change northPoleVec m + (e - northPoleVec m) = e; abel

lemma eq_smul_unitBall_of_innerSupportFun_const {n : ℕ} {L : ConvexBody (E n)} {r : ℝ} (hr : 0 < r)
    (hconst : ∀ x : Sphere n, L.innerSupportFun x.1 = r) :
    L = r • unitBall n := by
  have hinner : ∀ u : E n, L.innerSupportFun u = (r • unitBall n).innerSupportFun u := fun u => by
    rw [← supportFn_eq_innerSupportFun (r • unitBall n), supportFn_smul_body _ hr.le,
      supportFn_unitBall]
    by_cases hu : u = 0
    · subst hu; simp [L.innerSupportFun_zero]
    · have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu
      let e : Sphere n := ⟨‖u‖⁻¹ • u, by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hun.le),
          inv_mul_cancel₀ hun.ne']⟩
      have hu_eq : u = ‖u‖ • e.1 := by
        dsimp only [e]; rw [smul_smul, mul_inv_cancel₀ hun.ne', one_smul]
      conv_lhs => rw [hu_eq]
      rw [L.innerSupportFun_smul_of_nonneg _ hun.le, hconst e]; ring
  apply ConvexBody.ext
  rw [ConvexBody.coe_eq_halfspaces L, ConvexBody.coe_eq_halfspaces (r • unitBall n)]
  ext x; simp [hinner]

/-- If `L ∈ 𝒦_o` (`1 ≤ m`) has `C²` support function on `ℝ^{m+1} \ {0}` and `⟪∇ h_L x, v⟫ = 0`
for every `x ∈ 𝕊^m` and every tangent vector `v ⊥ x`, then `h_L` is constant on `𝕊^m` and
`L = r • unitBall (m + 1)` for some `r > 0`. -/
theorem eq_smul_unitBall_of_tangential_grad_zero {m : ℕ} (hm : 1 ≤ m)
    {L : ConvexBody (E (m + 1))} (hL : HasOriginInInterior L)
    (hcd : ContDiffOn ℝ 2 L.innerSupportFun ({0}ᶜ : Set (E (m + 1))))
    (hgrad0 : ∀ x : Sphere (m + 1), ∀ v : E (m + 1), ⟪x.1, v⟫ = 0 →
      ⟪∇ L.innerSupportFun x.1, v⟫ = 0) :
    ∃ r : ℝ, 0 < r ∧ L = r • unitBall (m + 1) := by
  let x₀ : Sphere (m + 1) := ⟨northPoleVec m, by simp [northPoleVec]⟩
  set r : ℝ := L.innerSupportFun x₀.1
  have hr : 0 < r := by
    dsimp only [r]
    rw [← supportFn_eq_innerSupportFun]
    exact supportOnSphere_pos_of_hasOriginInInterior hL x₀
  -- Along any great circle `γ(t) = cos t • a + sin t • b` (`‖a‖ = ‖b‖ = 1`, `a ⊥ b`), `h_L ∘ γ` is constant.
  have hgreat : ∀ (a b : E (m + 1)), ‖a‖ = 1 → ‖b‖ = 1 → ⟪a, b⟫ = 0 → ∀ t : ℝ,
      L.innerSupportFun (Real.cos t • a + Real.sin t • b) = L.innerSupportFun a := by
    intro a b ha hb hab
    let γ : ℝ → E (m + 1) := fun t => Real.cos t • a + Real.sin t • b
    let γ' : ℝ → E (m + 1) := fun t => (-Real.sin t) • a + Real.cos t • b
    have hγ_norm : ∀ t, ‖γ t‖ = 1 := fun t => by
      have hsq : ‖γ t‖ ^ 2 = 1 := by
        dsimp only [γ]
        rw [norm_add_sq_real, norm_smul, norm_smul, ha, hb, mul_one, mul_one,
          real_inner_smul_left, real_inner_smul_right, hab, Real.norm_eq_abs, Real.norm_eq_abs,
          sq_abs, sq_abs]
        have := Real.cos_sq_add_sin_sq t; linarith
      nlinarith [norm_nonneg (γ t)]
    have hγ_orth : ∀ t, ⟪γ t, γ' t⟫ = 0 := fun t => by
      have hba : ⟪b, a⟫ = 0 := by rw [real_inner_comm, hab]
      dsimp only [γ, γ']
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, ha, hb, hab, hba]
      ring
    have hγ_deriv : ∀ t, HasDerivAt γ (γ' t) t := fun t =>
      ((Real.hasDerivAt_cos t).smul_const a).add ((Real.hasDerivAt_sin t).smul_const b)
    have hcomp_deriv : ∀ t, HasDerivAt (fun s => L.innerSupportFun (γ s)) 0 t := fun t => by
      have hne : γ t ≠ 0 := norm_pos_iff.mp (by rw [hγ_norm t]; exact one_pos)
      have hdiff : DifferentiableAt ℝ L.innerSupportFun (γ t) :=
        (hcd.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hne)).differentiableAt (by norm_num)
      have hd := hdiff.hasGradientAt.hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
      rw [toDual_apply_apply] at hd
      have h0 : ⟪∇ L.innerSupportFun (γ t), γ' t⟫ = 0 :=
        hgrad0 ⟨γ t, mem_sphere_zero_iff_norm.mpr (hγ_norm t)⟩ (γ' t) (hγ_orth t)
      rwa [h0] at hd
    intro t
    have hconst := is_const_of_deriv_eq_zero (fun s => (hcomp_deriv s).differentiableAt)
      (fun s => (hcomp_deriv s).deriv) t 0
    simpa [γ] using hconst
  -- Any `x ∈ Sphere (m + 1)` is connected to `x₀` by at most two great-circle arcs.
  have hconst : ∀ x : Sphere (m + 1), L.innerSupportFun x.1 = r := fun x => by
    have hx_norm : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
    have hx₀_norm : ‖x₀.1‖ = 1 := mem_sphere_zero_iff_norm.mp x₀.2
    let e₁ : E (m + 1) := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
    have he₁_norm : ‖e₁‖ = 1 := by simp [e₁]
    have he₁_orth : ⟪x₀.1, e₁⟫ = 0 := by
      have hne : (⟨0, by omega⟩ : Fin (m + 1)) ≠ Fin.last m := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      change ⟪northPoleVec m, EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)⟫ = 0
      rw [EuclideanSpace.inner_single_right, one_mul, northPoleVec]
      exact Pi.single_eq_of_ne hne 1
    by_cases hcol : x.1 - ⟪x₀.1, x.1⟫ • x₀.1 = 0
    · have hxeq : x.1 = ⟪x₀.1, x.1⟫ • x₀.1 := sub_eq_zero.mp hcol
      have hsq : ⟪x₀.1, x.1⟫ ^ 2 = 1 := by
        have := congrArg (fun z : E (m + 1) => ‖z‖ ^ 2) hxeq
        rw [hx_norm, norm_smul, hx₀_norm, Real.norm_eq_abs, mul_one, one_pow, sq_abs] at this
        linarith
      rcases sq_eq_one_iff.mp hsq with h1 | hm1
      · rw [hxeq, h1, one_smul]
      · rw [hxeq, hm1, neg_one_smul]
        have h1 := hgreat x₀.1 e₁ hx₀_norm he₁_norm he₁_orth Real.pi
        simpa [Real.cos_pi, Real.sin_pi] using h1
    · set w : E (m + 1) := x.1 - ⟪x₀.1, x.1⟫ • x₀.1
      have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hcol
      set b : E (m + 1) := ‖w‖⁻¹ • w
      have hb_norm : ‖b‖ = 1 := by
        dsimp only [b]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hwn.le), inv_mul_cancel₀ hwn.ne']
      have hb_orth : ⟪x₀.1, b⟫ = 0 := by
        dsimp only [b, w]
        rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right,
          real_inner_self_eq_norm_sq, hx₀_norm, one_pow, mul_one, sub_self, mul_zero]
      have hw_sq : ‖w‖ ^ 2 = 1 - ⟪x₀.1, x.1⟫ ^ 2 := by
        dsimp only [w]
        rw [norm_sub_sq_real, hx_norm, norm_smul, hx₀_norm, mul_one, Real.norm_eq_abs, sq_abs,
          real_inner_smul_right, real_inner_comm x.1 x₀.1]; ring
      have hle1 : |⟪x₀.1, x.1⟫| ≤ 1 := by
        have := abs_real_inner_le_norm x₀.1 x.1; rw [hx₀_norm, hx_norm, mul_one] at this; exact this
      set t : ℝ := Real.arccos ⟪x₀.1, x.1⟫
      have hcos : Real.cos t = ⟪x₀.1, x.1⟫ := Real.cos_arccos (abs_le.mp hle1).1 (abs_le.mp hle1).2
      have hsin : Real.sin t = ‖w‖ := by
        rw [Real.sin_arccos, ← hw_sq, Real.sqrt_sq hwn.le]
      have hx_eq : Real.cos t • x₀.1 + Real.sin t • b = x.1 := by
        rw [hcos, hsin]
        dsimp only [b, w]
        rw [smul_smul, mul_inv_cancel₀ hwn.ne', one_smul]; abel
      rw [← hx_eq]
      exact hgreat x₀.1 b hx₀_norm hb_norm hb_orth t
  exact ⟨r, hr, eq_smul_unitBall_of_innerSupportFun_const hr hconst⟩

end UnifiedFlow.Rigidity.BCD
