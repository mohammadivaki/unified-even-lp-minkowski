/-
Adapted from M. N. Ivaki's Lean formalization of Iterations of curvature images,
ConvexGeometry/SupportFunction, MixedVolumeBridge and BusemannAndDivergence.
https://github.com/mohammadivaki/curvature-image-iterations/tree/227beb432bfb0c299e064e6afa2874f45d234097/CurvatureImageIterations
-/
module

public import UnifiedFlow.Vendor.PaperLib.Geometry.Convex.CentroaffineSupport.PolarDuality

/-! # Support functions and orthogonal changes of coordinates -/

@[expose] public section
noncomputable section

open scoped RealInnerProductSpace Pointwise Topology NNReal ContDiff Gradient Matrix Classical
open Set Metric Filter InnerProductSpace

namespace UnifiedFlow.Rigidity.BCD

/-- The `n`-dimensional Euclidean space `ℝⁿ`. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The unit sphere `𝕊ⁿ⁻¹` inside `ℝⁿ`. -/
abbrev Sphere (n : ℕ) := Metric.sphere (0 : E n) 1

/-- `K ∈ 𝒦_o`: convex body containing the origin in its interior. -/
def HasOriginInInterior {n : ℕ} (K : ConvexBody (E n)) : Prop :=
  (0 : E n) ∈ interior (K : Set (E n))

/-- The closed unit Euclidean ball `B ⊂ ℝⁿ` as a `ConvexBody`. -/
def unitBall (n : ℕ) : ConvexBody (E n) where
  carrier := Metric.closedBall (0 : E n) 1
  convex' := convex_closedBall 0 1
  isCompact' := isCompact_closedBall 0 1
  nonempty' := ⟨0, Metric.mem_closedBall_self zero_le_one⟩

@[simp]
theorem coe_unitBall (n : ℕ) :
    (unitBall n : Set (E n)) = Metric.closedBall (0 : E n) 1 := rfl

/-- Image of a convex body under a linear map `A : ℝⁿ →ₗ ℝⁿ`. -/
def linearImage {n : ℕ} (A : E n →ₗ[ℝ] E n) (K : ConvexBody (E n)) : ConvexBody (E n) where
  carrier := A '' (K : Set (E n))
  convex' := K.convex.linear_image A
  isCompact' := K.isCompact.image A.continuous_of_finiteDimensional
  nonempty' := K.nonempty.image A

@[simp]
theorem coe_linearImage {n : ℕ} (A : E n →ₗ[ℝ] E n) (K : ConvexBody (E n)) :
    (linearImage A K : Set (E n)) = A '' (K : Set (E n)) := rfl

theorem hasOriginInInterior_linearImage {n : ℕ} {A : E n ≃ₗ[ℝ] E n} {K : ConvexBody (E n)}
    (hK : HasOriginInInterior K) :
    HasOriginInInterior (linearImage (A : E n →ₗ[ℝ] E n) K) := by
  have hopen : IsOpenMap (A : E n → E n) := A.toContinuousLinearEquiv.isOpenMap
  have h0 : (0 : E n) ∈ A '' interior (K : Set (E n)) := ⟨0, hK, map_zero A⟩
  exact interior_maximal (Set.image_mono interior_subset) (hopen _ isOpen_interior) h0

/-- Support function `h_K(u) = max_{x ∈ K} ⟪x, u⟫`. -/
noncomputable def supportFn {n : ℕ} (K : ConvexBody (E n)) (u : E n) : ℝ :=
  sSup ((fun x : E n => ⟪x, u⟫) '' (K : Set (E n)))

/-- Support function restricted to the unit sphere `𝕊ⁿ⁻¹`. -/
noncomputable def supportOnSphere {n : ℕ} (K : ConvexBody (E n)) (u : Sphere n) : ℝ :=
  supportFn K u.1

theorem bddAbove_inner_image {n : ℕ} (K : ConvexBody (E n)) (u : E n) :
    BddAbove ((fun x : E n => ⟪x, u⟫) '' (K : Set (E n))) :=
  (K.isCompact.image (Continuous.inner (𝕜 := ℝ) continuous_id continuous_const)).bddAbove

theorem exists_mem_supportFn_eq {n : ℕ} (K : ConvexBody (E n)) (u : E n) :
    ∃ x ∈ K, ⟪x, u⟫ = supportFn K u := by
  obtain ⟨x, hx, hmax⟩ := K.isCompact.exists_isMaxOn K.nonempty
    (Continuous.inner (𝕜 := ℝ) continuous_id continuous_const).continuousOn
  refine ⟨x, hx, le_antisymm ?_ ?_⟩
  · exact le_csSup (bddAbove_inner_image K u) ⟨x, hx, rfl⟩
  · exact csSup_le (K.nonempty.image _) (by rintro _ ⟨y, hy, rfl⟩; exact hmax hy)

theorem inner_le_supportFn {n : ℕ} {K : ConvexBody (E n)} {x : E n} (hx : x ∈ K) (u : E n) :
    ⟪x, u⟫ ≤ supportFn K u :=
  le_csSup (bddAbove_inner_image K u) ⟨x, hx, rfl⟩

theorem supportFn_le_iff {n : ℕ} {K : ConvexBody (E n)} {u : E n} {c : ℝ} :
    supportFn K u ≤ c ↔ ∀ x ∈ K, ⟪x, u⟫ ≤ c := by
  constructor
  · intro h x hx; exact (inner_le_supportFn hx u).trans h
  · intro h
    obtain ⟨x, hx, hxeq⟩ := exists_mem_supportFn_eq K u
    rw [← hxeq]
    exact h x hx

theorem supportFn_smul_vec {n : ℕ} (K : ConvexBody (E n)) {c : ℝ} (hc : 0 ≤ c) (u : E n) :
    supportFn K (c • u) = c * supportFn K u := by
  apply le_antisymm
  · rw [supportFn_le_iff]
    intro x hx
    rw [real_inner_smul_right]
    exact mul_le_mul_of_nonneg_left (inner_le_supportFn hx u) hc
  · obtain ⟨x, hx, hxeq⟩ := exists_mem_supportFn_eq K u
    rw [← hxeq, ← real_inner_smul_right]
    exact inner_le_supportFn hx (c • u)

theorem supportFn_smul_body {n : ℕ} (K : ConvexBody (E n)) {c : ℝ} (hc : 0 ≤ c) (u : E n) :
    supportFn (c • K) u = c * supportFn K u := by
  apply le_antisymm
  · rw [supportFn_le_iff]
    rintro y ⟨x, hx, rfl⟩
    rw [real_inner_smul_left]
    exact mul_le_mul_of_nonneg_left (inner_le_supportFn hx u) hc
  · obtain ⟨x, hx, hxeq⟩ := exists_mem_supportFn_eq K u
    have hmem : c • x ∈ c • K := Set.smul_mem_smul_set hx
    have hle := inner_le_supportFn hmem u
    rw [real_inner_smul_left, hxeq] at hle
    exact hle

theorem supportFn_unitBall {n : ℕ} (u : E n) : supportFn (unitBall n) u = ‖u‖ := by
  apply le_antisymm
  · rw [supportFn_le_iff]
    intro x hx
    change x ∈ Metric.closedBall (0 : E n) 1 at hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    calc ⟪x, u⟫ ≤ ‖x‖ * ‖u‖ := real_inner_le_norm x u
      _ ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right hx (norm_nonneg u)
      _ = ‖u‖ := one_mul _
  · by_cases hu : u = 0
    · rw [hu,norm_zero,supportFn,← ConvexBody.innerSupportFun_def,ConvexBody.innerSupportFun_zero]
    · have hnorm : 0 < ‖u‖ := norm_pos_iff.mpr hu
      have hmem : ‖u‖⁻¹ • u ∈ unitBall n := by
        change ‖u‖⁻¹ • u ∈ Metric.closedBall (0 : E n) 1
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hnorm), inv_mul_cancel₀ hnorm.ne']
      have hle := inner_le_supportFn hmem u
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        inv_mul_cancel₀ hnorm.ne', one_mul] at hle
      exact hle

theorem supportFn_eq_innerSupportFun {n : ℕ} (K : ConvexBody (E n)) (u : E n) :
    supportFn K u = K.innerSupportFun u := (K.innerSupportFun_def u).symm

theorem supportOnSphere_pos_of_hasOriginInInterior {n : ℕ} {K : ConvexBody (E n)}
    (hK : HasOriginInInterior K) (u : Sphere n) : 0 < supportOnSphere K u := by
  rw [supportOnSphere,supportFn_eq_innerSupportFun]
  exact K.zero_mem_interior_iff_forall_sphere_pos.mp hK u

/-- Homeomorphism of `Sphere n` induced by a linear isometry equivalence `T : E n ≃ₗᵢ[ℝ] E n`. -/
def sphereHomeomorphOfLinearIsometryEquiv {n : ℕ} (T : E n ≃ₗᵢ[ℝ] E n) :
    Sphere n ≃ₜ Sphere n where
  toFun u := ⟨T u.1, by simp [mem_sphere_zero_iff_norm.mp u.2]⟩
  invFun u := ⟨T.symm u.1, by simp [mem_sphere_zero_iff_norm.mp u.2]⟩
  left_inv u := by ext; simp
  right_inv u := by ext; simp
  continuous_toFun := (T.continuous.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (T.symm.continuous.comp continuous_subtypeVal).subtype_mk _

end UnifiedFlow.Rigidity.BCD
