module

public import Mathlib.Analysis.Convex.Body
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Analysis.Convex.Topology

@[expose] public section

/-!
# Convex Bodies, Support Functions, and Hausdorff Distance

This module develops the concrete Euclidean convex-geometry foundation for
Mohammad N. Ivaki's *Iterations of curvature images* (Mathematika 66 (2020), 640–648):

* Ambient Euclidean space `E n = EuclideanSpace ℝ (Fin n)` and unit sphere `Sphere n`.
* Predicates `HasOriginInInterior` ($\mathcal{K}_o$) and `IsOriginSymmetric` ($\mathcal{K}_e$)
  on Mathlib's `ConvexBody (E n)`.
* Support function `supportFn K u = sup_{x ∈ K} ⟪x, u⟫`, proved attained, sublinear,
  Lipschitz continuous, and determining `K` uniquely via nearest-point projection.
* Exact equivalence between the Hausdorff metric `dist K L` on `ConvexBody (E n)` and
  the uniform distance `sup_{u ∈ S^{n-1}} |h_K(u) - h_L(u)|`.
-/

open scoped RealInnerProductSpace Pointwise Topology
open Set Metric Filter

namespace CurvatureImageIterations

noncomputable section

private theorem mem_interior_iff_exists_ball {X : Type*} [PseudoMetricSpace X]
    {s : Set X} {x : X} :
    x ∈ interior s ↔ ∃ r > 0, Metric.ball x r ⊆ s := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]

/-- The `n`-dimensional Euclidean space `ℝⁿ`. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The unit sphere `𝕊ⁿ⁻¹` inside `ℝⁿ`. -/
abbrev Sphere (n : ℕ) := Metric.sphere (0 : E n) 1

/-- `K ∈ 𝒦_o`: convex body containing the origin in its interior. -/
def HasOriginInInterior {n : ℕ} (K : ConvexBody (E n)) : Prop :=
  (0 : E n) ∈ interior (K : Set (E n))

/-- `K ∈ 𝒦_e`: origin-symmetric convex body. -/
def IsOriginSymmetric {n : ℕ} (K : ConvexBody (E n)) : Prop :=
  ∀ x : E n, x ∈ K → -x ∈ K

/-- The closed unit Euclidean ball `B ⊂ ℝⁿ` as a `ConvexBody`. -/
def unitBall (n : ℕ) : ConvexBody (E n) where
  carrier := Metric.closedBall (0 : E n) 1
  convex' := convex_closedBall 0 1
  isCompact' := isCompact_closedBall 0 1
  nonempty' := ⟨0, Metric.mem_closedBall_self zero_le_one⟩

@[simp]
theorem coe_unitBall (n : ℕ) :
    (unitBall n : Set (E n)) = Metric.closedBall (0 : E n) 1 := rfl

theorem hasOriginInInterior_unitBall (n : ℕ) : HasOriginInInterior (unitBall n) := by
  rw [HasOriginInInterior, coe_unitBall]
  exact interior_mono Metric.ball_subset_closedBall
    (by rw [Metric.isOpen_ball.interior_eq]; exact Metric.mem_ball_self zero_lt_one)

theorem isOriginSymmetric_unitBall (n : ℕ) : IsOriginSymmetric (unitBall n) := by
  intro x hx
  change x ∈ Metric.closedBall (0 : E n) 1 at hx
  change -x ∈ Metric.closedBall (0 : E n) 1
  simpa [Metric.mem_closedBall] using hx

/-- Translation of a convex body: `translate K x = K + x = {y + x | y ∈ K}`. -/
def translate {n : ℕ} (K : ConvexBody (E n)) (x : E n) : ConvexBody (E n) where
  carrier := (fun y => y + x) '' (K : Set (E n))
  convex' := by
    rintro _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩ a b ha hb hab
    refine ⟨a • y₁ + b • y₂, K.convex hy₁ hy₂ ha hb hab, ?_⟩
    rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]
  isCompact' := K.isCompact.image (continuous_id.add continuous_const)
  nonempty' := K.nonempty.image _

@[simp]
theorem mem_translate {n : ℕ} {K : ConvexBody (E n)} {x y : E n} :
    y ∈ translate K x ↔ y - x ∈ K := by
  change y ∈ (fun z => z + x) '' (K : Set (E n)) ↔ y - x ∈ (K : Set (E n))
  constructor
  · rintro ⟨z, hz, rfl⟩; simpa using hz
  · intro hy; exact ⟨y - x, hy, sub_add_cancel y x⟩

@[simp]
theorem translate_zero {n : ℕ} (K : ConvexBody (E n)) : translate K 0 = K := by
  ext y; simp

theorem translate_translate {n : ℕ} (K : ConvexBody (E n)) (x y : E n) :
    translate (translate K x) y = translate K (x + y) := by
  ext z; simp [sub_sub, add_comm]

theorem hasOriginInInterior_translate_neg {n : ℕ} {K : ConvexBody (E n)} {x : E n}
    (hx : x ∈ interior (K : Set (E n))) :
    HasOriginInInterior (translate K (-x)) := by
  rw [mem_interior_iff_exists_ball] at hx
  rw [HasOriginInInterior, mem_interior_iff_exists_ball]
  obtain ⟨r, hr, hsub⟩ := hx
  refine ⟨r, hr, fun y hy => ?_⟩
  rw [SetLike.mem_coe, mem_translate, sub_neg_eq_add]
  apply hsub
  simpa [Metric.mem_ball, dist_eq_norm] using hy

theorem mem_interior_of_hasOriginInInterior_translate_neg {n : ℕ} {K : ConvexBody (E n)} {x : E n}
    (hx : HasOriginInInterior (translate K (-x))) :
    x ∈ interior (K : Set (E n)) := by
  rw [HasOriginInInterior, mem_interior_iff_exists_ball] at hx
  rw [mem_interior_iff_exists_ball]
  obtain ⟨r, hr, hsub⟩ := hx
  refine ⟨r, hr, fun y hy => ?_⟩
  have h1 : y - x ∈ Metric.ball (0 : E n) r := by
    simpa [Metric.mem_ball, dist_eq_norm] using hy
  have h2 := hsub h1
  rw [SetLike.mem_coe, mem_translate, sub_neg_eq_add, sub_add_cancel] at h2
  exact h2

/-- Image of a convex body under a linear map `A : ℝⁿ →ₗ ℝⁿ`. -/
def linearImage {n : ℕ} (A : E n →ₗ[ℝ] E n) (K : ConvexBody (E n)) : ConvexBody (E n) where
  carrier := A '' (K : Set (E n))
  convex' := K.convex.linear_image A
  isCompact' := K.isCompact.image A.continuous_of_finiteDimensional
  nonempty' := K.nonempty.image A

@[simp]
theorem coe_linearImage {n : ℕ} (A : E n →ₗ[ℝ] E n) (K : ConvexBody (E n)) :
    (linearImage A K : Set (E n)) = A '' (K : Set (E n)) := rfl

@[simp]
theorem linearImage_id {n : ℕ} (K : ConvexBody (E n)) :
    linearImage LinearMap.id K = K := by
  ext x; simp

theorem linearImage_comp {n : ℕ} (A B : E n →ₗ[ℝ] E n) (K : ConvexBody (E n)) :
    linearImage (A.comp B) K = linearImage A (linearImage B K) := by
  ext x; simp [Set.image_image]

theorem hasOriginInInterior_linearImage {n : ℕ} {A : E n ≃ₗ[ℝ] E n} {K : ConvexBody (E n)}
    (hK : HasOriginInInterior K) :
    HasOriginInInterior (linearImage (A : E n →ₗ[ℝ] E n) K) := by
  have hopen : IsOpenMap (A : E n → E n) := A.toContinuousLinearEquiv.isOpenMap
  have h0 : (0 : E n) ∈ A '' interior (K : Set (E n)) := ⟨0, hK, map_zero A⟩
  exact interior_maximal (Set.image_mono interior_subset) (hopen _ isOpen_interior) h0

/-- An origin-symmetric convex body with nonempty interior contains the origin in its interior. -/
theorem hasOriginInInterior_of_symmetric {n : ℕ} {K : ConvexBody (E n)}
    (hsym : IsOriginSymmetric K) (hint : (interior (K : Set (E n))).Nonempty) :
    HasOriginInInterior K := by
  obtain ⟨x₀, hx₀⟩ := hint
  rw [mem_interior_iff_exists_ball] at hx₀
  obtain ⟨r, hr, hball⟩ := hx₀
  rw [HasOriginInInterior, mem_interior_iff_exists_ball]
  refine ⟨r, hr, fun y hy => ?_⟩
  have h1 : x₀ + y ∈ (K : Set (E n)) := hball (by simpa [Metric.mem_ball, dist_eq_norm] using hy)
  have h2 : x₀ - y ∈ (K : Set (E n)) := hball (by
    rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
    simpa [sub_sub_cancel_left, norm_neg] using hy)
  have h3 : -(x₀ - y) ∈ (K : Set (E n)) := hsym _ h2
  have hcomb : (1 / 2 : ℝ) • (x₀ + y) + (1 / 2 : ℝ) • (-(x₀ - y)) = y := by
    rw [← smul_add]
    have : (x₀ + y) + -(x₀ - y) = (2 : ℝ) • y := by
      rw [two_smul]; abel
    rw [this, smul_smul]; norm_num
  rw [← hcomb]
  exact K.convex h1 h3 (by positivity) (by positivity) (by norm_num)

theorem hasOriginInInterior_smul {n : ℕ} {K : ConvexBody (E n)} {c : ℝ}
    (hc : 0 < c) (hK : HasOriginInInterior K) :
    HasOriginInInterior (c • K) := by
  rw [HasOriginInInterior, mem_interior_iff_exists_ball] at hK ⊢
  obtain ⟨r, hr, hsub⟩ := hK
  refine ⟨c * r, mul_pos hc hr, fun y hy => ?_⟩
  rw [ConvexBody.coe_smul]
  refine ⟨c⁻¹ • y, hsub ?_, smul_inv_smul₀ hc.ne' y⟩
  rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc)]
  rw [Metric.mem_ball, dist_zero_right] at hy
  rwa [inv_mul_lt_iff₀ hc]

/-! ### Support functions -/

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

theorem supportFn_mono {n : ℕ} {K L : ConvexBody (E n)} (hKL : K ≤ L) (u : E n) :
    supportFn K u ≤ supportFn L u := by
  rw [supportFn_le_iff]
  intro x hx
  exact inner_le_supportFn (hKL hx) u

@[simp]
theorem supportFn_zero_vec {n : ℕ} (K : ConvexBody (E n)) : supportFn K 0 = 0 := by
  obtain ⟨x, _, hx⟩ := exists_mem_supportFn_eq K 0
  rw [← hx, inner_zero_right]

theorem supportFn_add_vec {n : ℕ} (K : ConvexBody (E n)) (u v : E n) :
    supportFn K (u + v) ≤ supportFn K u + supportFn K v := by
  rw [supportFn_le_iff]
  intro x hx
  rw [inner_add_right]
  exact add_le_add (inner_le_supportFn hx u) (inner_le_supportFn hx v)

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

theorem supportFn_translate {n : ℕ} (K : ConvexBody (E n)) (x u : E n) :
    supportFn (translate K x) u = supportFn K u + ⟪x, u⟫ := by
  apply le_antisymm
  · rw [supportFn_le_iff]
    intro y hy
    rw [mem_translate] at hy
    have : ⟪y, u⟫ = ⟪y - x, u⟫ + ⟪x, u⟫ := by rw [inner_sub_left]; ring
    linarith [inner_le_supportFn hy u]
  · obtain ⟨y, hy, hyeq⟩ := exists_mem_supportFn_eq K u
    have hmem : y + x ∈ translate K x := by rw [mem_translate]; simpa using hy
    have hle := inner_le_supportFn hmem u
    rw [inner_add_left, hyeq] at hle
    exact hle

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

theorem supportOnSphere_smul_body {n : ℕ} (K : ConvexBody (E n)) {c : ℝ} (hc : 0 ≤ c)
    (u : Sphere n) :
    supportOnSphere (c • K) u = c * supportOnSphere K u :=
  supportFn_smul_body K hc u.1

theorem supportFn_neg_of_symmetric {n : ℕ} {K : ConvexBody (E n)}
    (hsym : IsOriginSymmetric K) (u : E n) :
    supportFn K (-u) = supportFn K u := by
  apply le_antisymm
  · rw [supportFn_le_iff]
    intro x hx
    rw [inner_neg_right, ← inner_neg_left]
    exact inner_le_supportFn (hsym x hx) u
  · rw [supportFn_le_iff]
    intro x hx
    have h1 := inner_le_supportFn (hsym x hx) (-u)
    simpa [inner_neg_left, inner_neg_right] using h1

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
    · simp [hu]
    · have hnorm : 0 < ‖u‖ := norm_pos_iff.mpr hu
      have hmem : ‖u‖⁻¹ • u ∈ unitBall n := by
        change ‖u‖⁻¹ • u ∈ Metric.closedBall (0 : E n) 1
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hnorm), inv_mul_cancel₀ hnorm.ne']
      have hle := inner_le_supportFn hmem u
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        inv_mul_cancel₀ hnorm.ne', one_mul] at hle
      exact hle

@[simp]
theorem supportOnSphere_unitBall {n : ℕ} (u : Sphere n) :
    supportOnSphere (unitBall n) u = 1 := by
  rw [supportOnSphere, supportFn_unitBall]
  exact mem_sphere_zero_iff_norm.mp u.2

theorem abs_supportFn_sub_le {n : ℕ} {K : ConvexBody (E n)} {R : ℝ}
    (hR : ∀ x ∈ K, ‖x‖ ≤ R) (u v : E n) :
    |supportFn K u - supportFn K v| ≤ R * ‖u - v‖ := by
  have h1 : ∀ a b : E n, supportFn K a - supportFn K b ≤ R * ‖a - b‖ := by
    intro a b
    obtain ⟨x, hx, hxeq⟩ := exists_mem_supportFn_eq K a
    have hxb := inner_le_supportFn hx b
    have hdiff : ⟪x, a⟫ - ⟪x, b⟫ = ⟪x, a - b⟫ := (inner_sub_right x a b).symm
    calc supportFn K a - supportFn K b ≤ ⟪x, a⟫ - ⟪x, b⟫ := by linarith
      _ = ⟪x, a - b⟫ := hdiff
      _ ≤ ‖x‖ * ‖a - b‖ := real_inner_le_norm x (a - b)
      _ ≤ R * ‖a - b‖ := mul_le_mul_of_nonneg_right (hR x hx) (norm_nonneg _)
  rw [abs_le]
  refine ⟨?_, h1 u v⟩
  have h2 := h1 v u
  rw [norm_sub_rev] at h2
  linarith

theorem lipschitzWith_supportFn {n : ℕ} (K : ConvexBody (E n)) :
    ∃ R : NNReal, LipschitzWith R (supportFn K) := by
  obtain ⟨C, hCpos, hCbdd⟩ := K.isBounded.exists_pos_norm_le
  refine ⟨⟨C, hCpos.le⟩, LipschitzWith.of_dist_le_mul fun u v => ?_⟩
  rw [Real.dist_eq, dist_eq_norm]
  exact abs_supportFn_sub_le (fun x hx => hCbdd x hx) u v

theorem continuous_supportFn {n : ℕ} (K : ConvexBody (E n)) : Continuous (supportFn K) := by
  obtain ⟨R, hR⟩ := lipschitzWith_supportFn K
  exact hR.continuous

theorem continuous_supportOnSphere {n : ℕ} (K : ConvexBody (E n)) :
    Continuous (supportOnSphere K) :=
  (continuous_supportFn K).comp continuous_subtypeVal

/-! ### Characterization of membership, inclusion, and `𝒦_o` via support functions -/

/-- Support function recovery: `x ∈ K` iff `⟪x, u⟫ ≤ h_K(u)` for all `u ∈ 𝕊ⁿ⁻¹`.
Proved directly via nearest-point projection onto the compact convex set `K`. -/
theorem mem_iff_forall_inner_le_supportOnSphere {n : ℕ} {K : ConvexBody (E n)} {x : E n} :
    x ∈ K ↔ ∀ u : Sphere n, ⟪x, u.1⟫ ≤ supportOnSphere K u := by
  constructor
  · intro hx u; exact inner_le_supportFn hx u.1
  · intro hall
    by_contra hx
    obtain ⟨y, hy, hmin⟩ := K.isCompact.exists_isMinOn K.nonempty
      (continuous_const.sub continuous_id |>.norm.pow 2).continuousOn
    have hxy_ne : x - y ≠ 0 := sub_ne_zero.mpr (fun h => hx (h ▸ hy))
    have hxy_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr hxy_ne
    let u : Sphere n := ⟨‖x - y‖⁻¹ • (x - y), by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hxy_pos), inv_mul_cancel₀ hxy_pos.ne']⟩
    -- Nearest-point variational inequality: ∀ z ∈ K, ⟪z - y, x - y⟫ ≤ 0.
    have hproj : ∀ z ∈ K, ⟪z - y, x - y⟫ ≤ 0 := by
      intro z hz
      by_contra hpos
      push Not at hpos
      have hzn : z - y ≠ 0 := by
        intro h0; rw [h0, inner_zero_left] at hpos; exact lt_irrefl 0 hpos
      have hzn_pos : 0 < ‖z - y‖ ^ 2 := pow_pos (norm_pos_iff.mpr hzn) 2
      let t : ℝ := min 1 (⟪z - y, x - y⟫ / ‖z - y‖ ^ 2)
      have ht_pos : 0 < t := lt_min one_pos (div_pos hpos hzn_pos)
      have ht_le1 : t ≤ 1 := min_le_left _ _
      have ht_le : t ≤ ⟪z - y, x - y⟫ / ‖z - y‖ ^ 2 := min_le_right _ _
      have hw : (1 - t) • y + t • z ∈ (K : Set (E n)) :=
        K.convex hy hz (by linarith) ht_pos.le (by ring)
      have hmin_w : ‖x - y‖ ^ 2 ≤ ‖x - ((1 - t) • y + t • z)‖ ^ 2 := hmin hw
      have hdiff : x - ((1 - t) • y + t • z) = (x - y) - t • (z - y) := by
        module
      have hexp : ‖(x - y) - t • (z - y)‖ ^ 2 =
          ‖x - y‖ ^ 2 - 2 * ⟪x - y, t • (z - y)⟫ + ‖t • (z - y)‖ ^ 2 :=
        norm_sub_sq_real (x - y) (t • (z - y))
      rw [hdiff, hexp, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos,
        real_inner_smul_right, real_inner_comm (z - y) (x - y)] at hmin_w
      have hlt : t * ‖z - y‖ ^ 2 ≤ ⟪z - y, x - y⟫ := (le_div_iff₀ hzn_pos).mp ht_le
      have : t * (t * ‖z - y‖ ^ 2 - 2 * ⟪z - y, x - y⟫) < 0 :=
        mul_neg_of_pos_of_neg ht_pos (by linarith)
      nlinarith
    have hsu : supportOnSphere K u ≤ ⟪y, u.1⟫ := by
      rw [supportOnSphere, supportFn_le_iff]
      intro z hz
      have hle := hproj z hz
      have h1 : ⟪z, u.1⟫ - ⟪y, u.1⟫ = ‖x - y‖⁻¹ * ⟪z - y, x - y⟫ := by
        rw [← inner_sub_left, real_inner_smul_right]
      have h2 : ‖x - y‖⁻¹ * ⟪z - y, x - y⟫ ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hxy_pos.le) hle
      linarith
    have hxu : ⟪x, u.1⟫ - ⟪y, u.1⟫ = ‖x - y‖ := by
      rw [← inner_sub_left, real_inner_smul_right, real_inner_self_eq_norm_sq, sq,
        ← mul_assoc, inv_mul_cancel₀ hxy_pos.ne', one_mul]
    have hcontra := hall u
    linarith

theorem le_iff_supportOnSphere_le {n : ℕ} {K L : ConvexBody (E n)} :
    K ≤ L ↔ ∀ u : Sphere n, supportOnSphere K u ≤ supportOnSphere L u := by
  constructor
  · intro hKL u; exact supportFn_mono hKL u.1
  · intro h x hx
    rw [mem_iff_forall_inner_le_supportOnSphere]
    intro u
    exact (inner_le_supportFn hx u.1).trans (h u)

theorem ext_of_supportOnSphere_eq {n : ℕ} {K L : ConvexBody (E n)}
    (h : ∀ u : Sphere n, supportOnSphere K u = supportOnSphere L u) : K = L :=
  le_antisymm (le_iff_supportOnSphere_le.mpr fun u => (h u).le)
    (le_iff_supportOnSphere_le.mpr fun u => (h u).ge)

theorem closedBall_subset_iff_le_supportOnSphere {n : ℕ} {K : ConvexBody (E n)} {r : ℝ}
    (hr : 0 ≤ r) :
    Metric.closedBall (0 : E n) r ⊆ (K : Set (E n)) ↔
      ∀ u : Sphere n, r ≤ supportOnSphere K u := by
  have hball : ((r • unitBall n : ConvexBody (E n)) : Set (E n)) = Metric.closedBall (0 : E n) r := by
    ext x
    rw [ConvexBody.coe_smul, coe_unitBall]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hy ⊢
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr]
      calc r * ‖y‖ ≤ r * 1 := mul_le_mul_of_nonneg_left hy hr
        _ = r := mul_one r
    · intro hx
      rw [Metric.mem_closedBall, dist_zero_right] at hx
      rcases hr.eq_or_lt with rfl | hrpos
      · have hx0 : x = 0 := norm_le_zero_iff.mp hx
        exact ⟨0, Metric.mem_closedBall_self zero_le_one, by simp [hx0]⟩
      · refine ⟨r⁻¹ • x, ?_, smul_inv_smul₀ hrpos.ne' x⟩
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hrpos)]
        rwa [inv_mul_le_iff₀ hrpos, mul_one]
  rw [← hball]
  change r • unitBall n ≤ K ↔ _
  rw [le_iff_supportOnSphere_le]
  simp [supportOnSphere_smul_body _ hr]

theorem subset_closedBall_iff_supportOnSphere_le {n : ℕ} {K : ConvexBody (E n)} {R : ℝ}
    (hR : 0 ≤ R) :
    (K : Set (E n)) ⊆ Metric.closedBall (0 : E n) R ↔
      ∀ u : Sphere n, supportOnSphere K u ≤ R := by
  have hball : ((R • unitBall n : ConvexBody (E n)) : Set (E n)) = Metric.closedBall (0 : E n) R := by
    ext x
    rw [ConvexBody.coe_smul, coe_unitBall]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hy ⊢
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hR]
      calc R * ‖y‖ ≤ R * 1 := mul_le_mul_of_nonneg_left hy hR
        _ = R := mul_one R
    · intro hx
      rw [Metric.mem_closedBall, dist_zero_right] at hx
      rcases hR.eq_or_lt with rfl | hRpos
      · have hx0 : x = 0 := norm_le_zero_iff.mp hx
        exact ⟨0, Metric.mem_closedBall_self zero_le_one, by simp [hx0]⟩
      · refine ⟨R⁻¹ • x, ?_, smul_inv_smul₀ hRpos.ne' x⟩
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hRpos)]
        rwa [inv_mul_le_iff₀ hRpos, mul_one]
  rw [← hball]
  change K ≤ R • unitBall n ↔ _
  rw [le_iff_supportOnSphere_le]
  simp [supportOnSphere_smul_body _ hR]

theorem closedBall_subset_of_hasOriginInInterior {n : ℕ} {K : ConvexBody (E n)}
    (hK : HasOriginInInterior K) :
    ∃ r > 0, Metric.closedBall (0 : E n) r ⊆ (K : Set (E n)) := by
  rw [HasOriginInInterior, mem_interior_iff_exists_ball] at hK
  obtain ⟨ε, hε, hball⟩ := hK
  refine ⟨ε / 2, half_pos hε, (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball⟩

theorem hasOriginInInterior_of_closedBall_subset {n : ℕ} {K : ConvexBody (E n)} {r : ℝ}
    (hr : 0 < r) (hsub : Metric.closedBall (0 : E n) r ⊆ (K : Set (E n))) :
    HasOriginInInterior K := by
  rw [HasOriginInInterior, mem_interior_iff_exists_ball]
  exact ⟨r, hr, Metric.ball_subset_closedBall.trans hsub⟩

theorem hasOriginInInterior_of_pos_lower_bound {n : ℕ} {K : ConvexBody (E n)} {a : ℝ}
    (ha : 0 < a) (hlow : ∀ u : Sphere n, a ≤ supportOnSphere K u) :
    HasOriginInInterior K :=
  hasOriginInInterior_of_closedBall_subset ha
    ((closedBall_subset_iff_le_supportOnSphere ha.le).mpr hlow)

theorem exists_bounds_supportOnSphere {n : ℕ} {K : ConvexBody (E n)}
    (hK : HasOriginInInterior K) :
    ∃ a b : ℝ, 0 < a ∧ ∀ u : Sphere n, a ≤ supportOnSphere K u ∧ supportOnSphere K u ≤ b := by
  obtain ⟨a, ha, hball⟩ := closedBall_subset_of_hasOriginInInterior hK
  obtain ⟨b, hbpos, hbdd⟩ := K.isBounded.exists_pos_norm_le
  refine ⟨a, b, ha, fun u => ⟨?_, ?_⟩⟩
  · exact (closedBall_subset_iff_le_supportOnSphere ha.le).mp hball u
  · refine (subset_closedBall_iff_supportOnSphere_le hbpos.le).mp ?_ u
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hbdd x hx

theorem supportOnSphere_pos_of_hasOriginInInterior {n : ℕ} {K : ConvexBody (E n)}
    (hK : HasOriginInInterior K) (u : Sphere n) :
    0 < supportOnSphere K u := by
  obtain ⟨a, _, ha, h⟩ := exists_bounds_supportOnSphere hK
  exact ha.trans_le (h u).1

/-! ### Exact correspondence between Hausdorff distance and support functions -/

theorem supportOnSphere_sub_le_dist {n : ℕ} (K L : ConvexBody (E n)) (u : Sphere n) :
    supportOnSphere K u - supportOnSphere L u ≤ dist K L := by
  obtain ⟨x, hx, hxeq⟩ := exists_mem_supportFn_eq K u.1
  have hu1 : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
  have hinf : Metric.infDist x (L : Set (E n)) ≤ dist K L := by
    rw [← ConvexBody.hausdorffDist_coe]
    exact Metric.infDist_le_hausdorffDist_of_mem hx ConvexBody.hausdorffEDist_ne_top
  obtain ⟨y, hy, hymin⟩ := L.isCompact.exists_infDist_eq_dist L.nonempty x
  have hxy : ‖x - y‖ ≤ dist K L := by
    rw [← dist_eq_norm, ← hymin]
    exact hinf
  have hle : ⟪y, u.1⟫ ≤ supportOnSphere L u := inner_le_supportFn hy u.1
  calc supportOnSphere K u - supportOnSphere L u
      ≤ ⟪x, u.1⟫ - ⟪y, u.1⟫ := by rw [supportOnSphere, ← hxeq]; linarith
    _ = ⟪x - y, u.1⟫ := (inner_sub_left x y u.1).symm
    _ ≤ ‖x - y‖ * ‖u.1‖ := real_inner_le_norm (x - y) u.1
    _ = ‖x - y‖ := by rw [hu1, mul_one]
    _ ≤ dist K L := hxy

theorem abs_supportOnSphere_sub_le_dist {n : ℕ} (K L : ConvexBody (E n)) (u : Sphere n) :
    |supportOnSphere K u - supportOnSphere L u| ≤ dist K L := by
  rw [abs_le]
  refine ⟨?_, supportOnSphere_sub_le_dist K L u⟩
  have h := supportOnSphere_sub_le_dist L K u
  rw [dist_comm] at h
  linarith

theorem infDist_le_of_supportOnSphere_sub_le {n : ℕ} {K L : ConvexBody (E n)} {ε : ℝ}
    (hε : 0 ≤ ε) (h : ∀ u : Sphere n, supportOnSphere K u - supportOnSphere L u ≤ ε)
    {x : E n} (hx : x ∈ K) :
    Metric.infDist x (L : Set (E n)) ≤ ε := by
  obtain ⟨y, hy, hmin⟩ := L.isCompact.exists_isMinOn L.nonempty
    (continuous_const.sub continuous_id |>.norm.pow 2).continuousOn
  have hinf_le : Metric.infDist x (L : Set (E n)) ≤ ‖x - y‖ := by
    rw [← dist_eq_norm]
    exact Metric.infDist_le_dist_of_mem hy
  by_cases hxy : x = y
  · subst hxy
    rw [Metric.infDist_zero_of_mem hy]
    exact hε
  · have hxy_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    let u : Sphere n := ⟨‖x - y‖⁻¹ • (x - y), by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hxy_pos), inv_mul_cancel₀ hxy_pos.ne']⟩
    have hproj : ∀ z ∈ L, ⟪z - y, x - y⟫ ≤ 0 := by
      intro z hz
      by_contra hpos
      push Not at hpos
      have hzn : z - y ≠ 0 := by
        intro h0; rw [h0, inner_zero_left] at hpos; exact lt_irrefl 0 hpos
      have hzn_pos : 0 < ‖z - y‖ ^ 2 := pow_pos (norm_pos_iff.mpr hzn) 2
      let t : ℝ := min 1 (⟪z - y, x - y⟫ / ‖z - y‖ ^ 2)
      have ht_pos : 0 < t := lt_min one_pos (div_pos hpos hzn_pos)
      have ht_le1 : t ≤ 1 := min_le_left _ _
      have ht_le : t ≤ ⟪z - y, x - y⟫ / ‖z - y‖ ^ 2 := min_le_right _ _
      have hw : (1 - t) • y + t • z ∈ (L : Set (E n)) :=
        L.convex hy hz (by linarith) ht_pos.le (by ring)
      have hmin_w : ‖x - y‖ ^ 2 ≤ ‖x - ((1 - t) • y + t • z)‖ ^ 2 := hmin hw
      have hdiff : x - ((1 - t) • y + t • z) = (x - y) - t • (z - y) := by module
      have hexp : ‖(x - y) - t • (z - y)‖ ^ 2 =
          ‖x - y‖ ^ 2 - 2 * ⟪x - y, t • (z - y)⟫ + ‖t • (z - y)‖ ^ 2 :=
        norm_sub_sq_real (x - y) (t • (z - y))
      rw [hdiff, hexp, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos,
        real_inner_smul_right, real_inner_comm (z - y) (x - y)] at hmin_w
      have hlt : t * ‖z - y‖ ^ 2 ≤ ⟪z - y, x - y⟫ := (le_div_iff₀ hzn_pos).mp ht_le
      have : t * (t * ‖z - y‖ ^ 2 - 2 * ⟪z - y, x - y⟫) < 0 :=
        mul_neg_of_pos_of_neg ht_pos (by linarith)
      nlinarith
    have hsu : supportOnSphere L u ≤ ⟪y, u.1⟫ := by
      rw [supportOnSphere, supportFn_le_iff]
      intro z hz
      have h1 : ⟪z, u.1⟫ - ⟪y, u.1⟫ = ‖x - y‖⁻¹ * ⟪z - y, x - y⟫ := by
        rw [← inner_sub_left, real_inner_smul_right]
      have h2 : ‖x - y‖⁻¹ * ⟪z - y, x - y⟫ ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hxy_pos.le) (hproj z hz)
      linarith
    have hxu : ⟪x, u.1⟫ - ⟪y, u.1⟫ = ‖x - y‖ := by
      rw [← inner_sub_left, real_inner_smul_right, real_inner_self_eq_norm_sq, sq,
        ← mul_assoc, inv_mul_cancel₀ hxy_pos.ne', one_mul]
    have hxk : ⟪x, u.1⟫ ≤ supportOnSphere K u := inner_le_supportFn hx u.1
    have hdiff_le := h u
    exact hinf_le.trans (by linarith)

theorem dist_le_of_abs_supportOnSphere_sub_le {n : ℕ} {K L : ConvexBody (E n)} {ε : ℝ}
    (hε : 0 ≤ ε) (h : ∀ u : Sphere n, |supportOnSphere K u - supportOnSphere L u| ≤ ε) :
    dist K L ≤ ε := by
  rw [← ConvexBody.hausdorffDist_coe]
  refine Metric.hausdorffDist_le_of_infDist hε (fun x hx => ?_) (fun y hy => ?_)
  · exact infDist_le_of_supportOnSphere_sub_le hε (fun u => (abs_le.mp (h u)).2) hx
  · exact infDist_le_of_supportOnSphere_sub_le hε (fun u => by
      have := (abs_le.mp (h u)).1; linarith) hy

theorem tendsto_iff_uniform_supportOnSphere {n : ℕ} {K : ℕ → ConvexBody (E n)}
    {L : ConvexBody (E n)} :
    Tendsto K atTop (𝓝 L) ↔
      ∀ ε > 0, ∃ N : ℕ, ∀ i ≥ N, ∀ u : Sphere n,
        |supportOnSphere (K i) u - supportOnSphere L u| < ε := by
  rw [Metric.tendsto_atTop]
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, fun i hi u => ?_⟩
    exact (abs_supportOnSphere_sub_le_dist (K i) L u).trans_lt (hN i hi)
  · intro h ε hε
    obtain ⟨N, hN⟩ := h (ε / 2) (half_pos hε)
    refine ⟨N, fun i hi => ?_⟩
    have hle := dist_le_of_abs_supportOnSphere_sub_le (half_pos hε).le
      (fun u => (hN i hi u).le)
    linarith

/-- Linear maps act continuously on `ConvexBody (E n)` with respect to the Hausdorff metric. -/
theorem continuous_linearImage {n : ℕ} (A : E n →ₗ[ℝ] E n) :
    Continuous (linearImage A) := by
  let T : E n →L[ℝ] E n := A.toContinuousLinearMap
  have hA : ∀ x, A x = T x := fun _ => rfl
  refine Metric.continuous_iff.mpr fun K ε hε => ?_
  let C : ℝ := ‖T‖ + 1
  have hC : 0 < C := by positivity
  refine ⟨ε / C, div_pos hε hC, fun L hKL => ?_⟩
  have hdist : dist (linearImage A L) (linearImage A K) ≤ ‖T‖ * dist L K := by
    rw [← ConvexBody.hausdorffDist_coe]
    refine Metric.hausdorffDist_le_of_infDist (mul_nonneg (norm_nonneg T) dist_nonneg) ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨y, hy, hymin⟩ := K.isCompact.exists_infDist_eq_dist K.nonempty x
      have hinf : dist x y ≤ dist L K := by
        rw [← hymin, ← ConvexBody.hausdorffDist_coe]
        exact Metric.infDist_le_hausdorffDist_of_mem hx ConvexBody.hausdorffEDist_ne_top
      calc Metric.infDist (A x) (linearImage A K : Set (E n))
          ≤ dist (A x) (A y) := Metric.infDist_le_dist_of_mem ⟨y, hy, rfl⟩
        _ = ‖T (x - y)‖ := by rw [dist_eq_norm, hA, hA, ← map_sub]
        _ ≤ ‖T‖ * ‖x - y‖ := T.le_opNorm (x - y)
        _ = ‖T‖ * dist x y := by rw [dist_eq_norm]
        _ ≤ ‖T‖ * dist L K := mul_le_mul_of_nonneg_left hinf (norm_nonneg T)
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨x, hx, hxmin⟩ := L.isCompact.exists_infDist_eq_dist L.nonempty y
      have hinf : dist y x ≤ dist L K := by
        rw [← hxmin, dist_comm L K, ← ConvexBody.hausdorffDist_coe]
        exact Metric.infDist_le_hausdorffDist_of_mem hy ConvexBody.hausdorffEDist_ne_top
      calc Metric.infDist (A y) (linearImage A L : Set (E n))
          ≤ dist (A y) (A x) := Metric.infDist_le_dist_of_mem ⟨x, hx, rfl⟩
        _ = ‖T (y - x)‖ := by rw [dist_eq_norm, hA, hA, ← map_sub]
        _ ≤ ‖T‖ * ‖y - x‖ := T.le_opNorm (y - x)
        _ = ‖T‖ * dist y x := by rw [dist_eq_norm]
        _ ≤ ‖T‖ * dist L K := mul_le_mul_of_nonneg_left hinf (norm_nonneg T)
  calc dist (linearImage A L) (linearImage A K)
      ≤ ‖T‖ * dist L K := hdist
    _ ≤ C * dist L K := mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
    _ < C * (ε / C) := mul_lt_mul_of_pos_left hKL hC
    _ = ε := mul_div_cancel₀ ε hC.ne'

/-- Origin-symmetry is preserved under Hausdorff limits. -/
theorem isOriginSymmetric_of_tendsto {n : ℕ} {K : ℕ → ConvexBody (E n)}
    {L : ConvexBody (E n)} (hsym : ∀ i, IsOriginSymmetric (K i))
    (hlim : Tendsto K atTop (𝓝 L)) :
    IsOriginSymmetric L := by
  intro x hx
  rw [mem_iff_forall_inner_le_supportOnSphere] at hx ⊢
  intro u
  let nu : Sphere n := ⟨-u.1, by simp⟩
  have hneg : supportOnSphere L nu = supportOnSphere L u := by
    have ht1 : Tendsto (fun i => supportOnSphere (K i) nu) atTop (𝓝 (supportOnSphere L nu)) := by
      rw [Metric.tendsto_atTop] at hlim ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hlim ε hε
      exact ⟨N, fun i hi => by
        rw [Real.dist_eq]
        exact (abs_supportOnSphere_sub_le_dist (K i) L nu).trans_lt (hN i hi)⟩
    have ht2 : Tendsto (fun i => supportOnSphere (K i) u) atTop (𝓝 (supportOnSphere L u)) := by
      rw [Metric.tendsto_atTop] at hlim ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hlim ε hε
      exact ⟨N, fun i hi => by
        rw [Real.dist_eq]
        exact (abs_supportOnSphere_sub_le_dist (K i) L u).trans_lt (hN i hi)⟩
    have heq : (fun i => supportOnSphere (K i) nu) = (fun i => supportOnSphere (K i) u) := by
      funext i; exact supportFn_neg_of_symmetric (hsym i) u.1
    rw [heq] at ht1
    exact tendsto_nhds_unique ht1 ht2
  have h1 := hx nu
  rw [hneg] at h1
  simpa [nu, inner_neg_left, inner_neg_right] using h1

end

end CurvatureImageIterations
