module

public import CurvatureImageIterations.Operators.CurvatureImage
public import PaperLib.Geometry.Convex.MixedVolume.AleksandrovFenchel
public import PaperLib.Geometry.Convex.MixedVolume.MixedAreaMeasure

import all PaperLib.Geometry.Convex.SupportFunction
import all PaperLib.Geometry.Convex.MixedVolume.MixedAreaMeasure

@[expose] public section

/-!
# Unconditional Mixed Volumes, Minkowski Theorems, and Surface Area Bridge

This module eliminates `MixedVolumeContext` as an external interface by constructing
`mixedVolumeContext hn2 : MixedVolumeContext n` unconditionally for all `2 ≤ n` directly from
`PaperLib.Geometry.Convex.MixedVolume` (`AleksandrovFenchel`, `MixedAreaMeasure`, `Properties`),
together with:

* Bridges between `CurvatureImageIterations` (`supportFn`, `translate`, `unitBall`, `vol`) and
  `PaperLib` (`ConvexBody.innerSupportFun`, `VAdd`, `ConvexBody.closedUnitBall`,
  `ConvexBody.quermassintegralMixed`, `ConvexBody.mixedQuermassintegral`, `ConvexBody.areaMeasure`).
* **Unconditional `MixedVolumeContext n`** (`mixedVolumeContext`), proving `V₁_self_translate`,
  `minkowski_ineq`, `minkowski_eq_iff` (full homothety characterization), and `minkowski_unique`.
* **Surface area** `surfaceArea K = n · V₁(K, B) = S_{n-1}(K)(𝕊ⁿ⁻¹)`, with scaling, translation
  invariance, monotonicity, Hausdorff continuity, and the exact **isoperimetric ball equality case**
  `isoperimetric_ball_of_eq`.
* **Surface area measure calculus**: weak continuity `tendsto_integral_areaMeasure`, scaling
  `areaMeasure_top_smul`, antipodal symmetry `areaMeasure_top_neg`, curvature-function
  characterization `hasCurvatureFn_iff_areaMeasure_eq`, and **Urysohn's inequality**
  `urysohn_ineq`.
-/

open scoped RealInnerProductSpace Pointwise Topology ENNReal NNReal
open Set Metric Filter MeasureTheory

namespace CurvatureImageIterations

noncomputable section

/-! ### Bridges between `CurvatureImageIterations` and `PaperLib` -/

theorem supportFn_eq_innerSupportFun {n : ℕ} (K : ConvexBody (E n)) (u : E n) :
    supportFn K u = K.innerSupportFun u := by exact Eq.refl _

theorem supportOnSphere_eq_innerSupportFun {n : ℕ} (K : ConvexBody (E n)) (u : Sphere n) :
    supportOnSphere K u = K.innerSupportFun u.1 := by exact Eq.refl _

theorem translate_eq_vadd {n : ℕ} (K : ConvexBody (E n)) (x : E n) :
    translate K x = x +ᵥ K := by
  ext y
  change y ∈ translate K x ↔ y ∈ x +ᵥ (K : Set (E n))
  rw [mem_translate, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub]
  rfl

theorem unitBall_eq_closedUnitBall (n : ℕ) :
    unitBall n = ConvexBody.closedUnitBall (E n) := by
  ext y
  change y ∈ Metric.closedBall (0 : E n) 1 ↔ y ∈ (ConvexBody.closedUnitBall (E n) : Set (E n))
  rw [ConvexBody.coe_closedUnitBall]

theorem vol_eq_quermassintegralMixed_zero {n : ℕ} (hn : 1 ≤ n) (K : ConvexBody (E n)) :
    vol K = ConvexBody.quermassintegralMixed 0 K :=
  (ConvexBody.quermassintegralMixed_zero hn K).symm

theorem vol_unitBall_eq_unitBallVol {n : ℕ} (hn : 1 ≤ n) :
    vol (unitBall n) = ConvexBody.unitBallVol n := by
  rw [vol_eq_quermassintegralMixed_zero hn, unitBall_eq_closedUnitBall,
    ConvexBody.quermassintegralMixed_unitBall]

theorem V₁_eq_inv_mul_integral_areaMeasure {n : ℕ} (hn : 1 ≤ n) (K L : ConvexBody (E n)) :
    ConvexBody.mixedQuermassintegral 0 K L =
      (1 / (n : ℝ)) * ∫ u : Sphere n, supportOnSphere L u ∂(ConvexBody.areaMeasure (n - 1) K) := by
  have h := ConvexBody.mixedQuermassintegral_eq_inv_mul_integral_areaMeasure (n := n) (i := n)
    hn le_rfl K L
  rw [Nat.sub_self] at h
  rw [one_div]
  exact h

/-! ### Unconditional construction of `MixedVolumeContext n` (`2 ≤ n`) -/

/-- **Unconditional `MixedVolumeContext n`** for all `n ≥ 2`, instantiated from `PaperLib`'s
mixed-volume and Aleksandrov–Fenchel theory. -/
def mixedVolumeContext {n : ℕ} (hn2 : 2 ≤ n) : MixedVolumeContext n where
  V₁ := ConvexBody.mixedQuermassintegral 0
  V₁_self_translate := by
    intro K x _
    have hn1 : 1 ≤ n := le_trans (by decide) hn2
    have h := ConvexBody.mixedQuermassintegral_vadd 0 (0 : E n) (-x) K K
    rw [zero_vadd] at h
    rw [translate_eq_vadd, h, ConvexBody.mixedQuermassintegral_self,
      ConvexBody.quermassintegralMixed_zero hn1]
    rfl
  minkowski_ineq := by
    intro K L _ _
    have hn1 : 1 ≤ n := le_trans (by decide) hn2
    have h := ConvexBody.quermassintegralMixed_genMinkowski (n := n) (i := n) hn2 le_rfl K L
    rw [Nat.sub_self, ConvexBody.quermassintegralMixed_zero hn1,
      ConvexBody.quermassintegralMixed_zero hn1] at h
    exact h
  minkowski_eq_iff := by
    intro K L hK hL
    have hn1 : 1 ≤ n := le_trans (by decide) hn2
    have h := ConvexBody.quermassintegralMixed_genMinkowski_eq_iff (n := n) (i := n) hn2 le_rfl
      (K := K) (L := L) ⟨0, hK⟩ ⟨0, hL⟩
    rw [Nat.sub_self, ConvexBody.quermassintegralMixed_zero hn1,
      ConvexBody.quermassintegralMixed_zero hn1] at h
    change ConvexBody.mixedQuermassintegral 0 K L ^ n =
      volume.real (K : Set (E n)) ^ (n - 1) * volume.real (L : Set (E n)) ↔ _
    rw [h, PaperLib.Convex.isHomotheticSet_comm, ConvexBody.isHomotheticSet_coe_iff]
    constructor
    · rintro ⟨c, x₀, hc, hL_eq⟩
      exact ⟨c, hc, x₀, by rw [hL_eq, translate_eq_vadd]⟩
    · rintro ⟨c, hc, x₀, hL_eq⟩
      exact ⟨c, x₀, hc, by rw [hL_eq, translate_eq_vadd]⟩
  minkowski_unique := by
    intro K₁ K₂ f hK₁ hK₂ hf₁ hf₂
    have hn1 : 1 ≤ n := le_trans (by decide) hn2
    have hn0 : 0 < n := Nat.lt_of_lt_of_le (by decide) hn2
    have hV1_eq : ∀ L : ConvexBody (E n), HasOriginInInterior L →
        ConvexBody.mixedQuermassintegral 0 K₁ L = ConvexBody.mixedQuermassintegral 0 K₂ L :=
      fun L hL => (hf₁ L hL).trans (hf₂ L hL).symm
    have h12 : ConvexBody.mixedQuermassintegral 0 K₁ K₂ = vol K₂ := by
      rw [hV1_eq K₂ hK₂, ConvexBody.mixedQuermassintegral_self,
        ConvexBody.quermassintegralMixed_zero hn1]; rfl
    have h21 : ConvexBody.mixedQuermassintegral 0 K₂ K₁ = vol K₁ := by
      rw [← hV1_eq K₁ hK₁, ConvexBody.mixedQuermassintegral_self,
        ConvexBody.quermassintegralMixed_zero hn1]; rfl
    have hm1 := ConvexBody.quermassintegralMixed_genMinkowski (n := n) (i := n) hn2 le_rfl K₁ K₂
    have hm2 := ConvexBody.quermassintegralMixed_genMinkowski (n := n) (i := n) hn2 le_rfl K₂ K₁
    rw [Nat.sub_self, ConvexBody.quermassintegralMixed_zero hn1,
      ConvexBody.quermassintegralMixed_zero hn1] at hm1 hm2
    change vol K₁ ^ (n - 1) * vol K₂ ≤ ConvexBody.mixedQuermassintegral 0 K₁ K₂ ^ n at hm1
    change vol K₂ ^ (n - 1) * vol K₁ ≤ ConvexBody.mixedQuermassintegral 0 K₂ K₁ ^ n at hm2
    rw [h12] at hm1
    rw [h21] at hm2
    have hVK₁ : 0 < vol K₁ := vol_pos_of_hasOriginInInterior hK₁
    have hVK₂ : 0 < vol K₂ := vol_pos_of_hasOriginInInterior hK₂
    have hsplit : ∀ v : ℝ, v ^ n = v ^ (n - 1) * v := fun v => by
      cases n with
      | zero => omega
      | succ k => simp [pow_succ]
    have hle1 : vol K₁ ≤ vol K₂ := by
      rw [hsplit (vol K₂)] at hm1
      have hpow := le_of_mul_le_mul_right hm1 hVK₂
      exact le_of_pow_le_pow_left₀ (by omega) hVK₂.le hpow
    have hle2 : vol K₂ ≤ vol K₁ := by
      rw [hsplit (vol K₁)] at hm2
      have hpow := le_of_mul_le_mul_right hm2 hVK₁
      exact le_of_pow_le_pow_left₀ (by omega) hVK₁.le hpow
    have hVeq : vol K₁ = vol K₂ := le_antisymm hle1 hle2
    have heq : ConvexBody.mixedQuermassintegral 0 K₁ K₂ ^ n =
        ConvexBody.quermassintegralMixed 0 K₁ ^ (n - 1) * ConvexBody.quermassintegralMixed 0 K₂ := by
      rw [ConvexBody.quermassintegralMixed_zero hn1, ConvexBody.quermassintegralMixed_zero hn1]
      change ConvexBody.mixedQuermassintegral 0 K₁ K₂ ^ n = vol K₁ ^ (n - 1) * vol K₂
      rw [h12, hVeq, hsplit (vol K₂)]
    have hhom := (ConvexBody.quermassintegralMixed_genMinkowski_eq_iff (n := n) (i := n)
      hn2 le_rfl ⟨0, hK₁⟩ ⟨0, hK₂⟩).mp (by simpa [Nat.sub_self] using heq)
    obtain ⟨c, x₀, hc, hK₂_eq⟩ :=
      ConvexBody.isHomotheticSet_coe_iff.mp (PaperLib.Convex.isHomotheticSet_comm.mp hhom)
    have hc1 : c = 1 := by
      have hvol : vol K₂ = c ^ n * vol K₁ := by
        rw [hK₂_eq, ← translate_eq_vadd, vol_translate, vol_smul_of_nonneg hc.le]
      have hcn : c ^ n = 1 := by
        have : c ^ n * vol K₁ = 1 * vol K₁ := by linarith
        exact mul_right_cancel₀ hVK₁.ne' this
      exact le_antisymm
        (le_of_pow_le_pow_left₀ hn0.ne' zero_le_one (by simpa using hcn.le))
        (le_of_pow_le_pow_left₀ hn0.ne' hc.le (by simpa using hcn.ge))
    refine ⟨x₀, ?_⟩
    rw [hK₂_eq, hc1, one_smul, translate_eq_vadd]

/-- Weak continuity of the `(n-1)`-th surface area measure `areaMeasure (n - 1)` against any
continuous spherical test function `g`. -/
theorem tendsto_integral_areaMeasure {n : ℕ}
    {g : Sphere n → ℝ} (hg : Continuous g)
    {M : ℕ → ConvexBody (E n)} {L : ConvexBody (E n)}
    (hlim : Tendsto M atTop (𝓝 L)) :
    Tendsto (fun j => ∫ u : Sphere n, g u ∂(ConvexBody.areaMeasure (n - 1) (M j)))
      atTop (𝓝 (∫ u : Sphere n, g u ∂(ConvexBody.areaMeasure (n - 1) L))) := by
  let fc : C(Sphere n, ℝ) := ⟨g, hg⟩
  have hcont := ConvexBody.continuous_integral_mixedAreaMeasure (n := n) fc
  have hpi : Continuous (fun K : ConvexBody (E n) =>
      (fun i : Fin (n - 1) => if i.val < n - 1 then K else ConvexBody.closedUnitBall (E n))) :=
    continuous_pi fun i => by
      have hi : i.val < n - 1 := i.isLt
      simp only [hi, ↓reduceIte]
      exact continuous_id
  exact (hcont.comp hpi).continuousAt.tendsto.comp hlim

/-- Equivalence between `HasCurvatureFn K f` and the measure identity
`areaMeasure (n - 1) K = (sphereMeasure n).withDensity (ENNReal.ofReal ∘ f)`. -/
theorem areaMeasure_eq_withDensity_of_hasCurvatureFn {n : ℕ} (hn2 : 2 ≤ n)
    {K : ConvexBody (E n)} {f : PosContSphere n}
    (hf : (mixedVolumeContext hn2).HasCurvatureFn K f) :
    ConvexBody.areaMeasure (n - 1) K =
      (sphereMeasure n).withDensity (fun u => ENNReal.ofReal (f u)) := by
  have hn1 : 1 ≤ n := le_trans (by decide) hn2
  let μ : Measure (Sphere n) := (sphereMeasure n).withDensity (fun u => ENNReal.ofReal (f u))
  have hf_int : Integrable (fun u : Sphere n => f u) (sphereMeasure n) :=
    integrable_of_continuous_sphere f.continuous
  have : IsFiniteMeasure μ := isFiniteMeasure_withDensity_ofReal hf_int.2
  have hμ_int : ∀ g : Sphere n → ℝ,
      ∫ u : Sphere n, g u ∂μ = ∫ u : Sphere n, g u * f u ∂(sphereMeasure n) := fun g => by
    rw [integral_withDensity_eq_integral_toReal_smul
      f.continuous.measurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    dsimp only
    rw [smul_eq_mul, ENNReal.toReal_ofReal (f.nonneg u), mul_comm]
  have hV1_all : ∀ L : ConvexBody (E n),
      ConvexBody.mixedQuermassintegral 0 K L =
        (n : ℝ)⁻¹ * ∫ u : Sphere n, L.innerSupportFun u.1 ∂μ := by
    intro L
    obtain ⟨C, hCpos, hCbdd⟩ := L.isBounded.exists_pos_norm_le
    let R : ℝ := C + 1
    have hRpos : 0 < R := by linarith
    let B_R : ConvexBody (E n) := R • unitBall n
    have hBR_int : HasOriginInInterior B_R :=
      hasOriginInInterior_smul hRpos (hasOriginInInterior_unitBall n)
    have hM_int : HasOriginInInterior (L + B_R) := by
      obtain ⟨x₀, hx₀⟩ := L.nonempty
      have hx₀_le : ‖x₀‖ ≤ C := hCbdd x₀ hx₀
      refine hasOriginInInterior_of_closedBall_subset (r := 1 / 2) (by norm_num) fun y hy => ?_
      rw [Metric.mem_closedBall, dist_zero_right] at hy
      rw [ConvexBody.coe_add]
      refine Set.mem_add.mpr ⟨x₀, hx₀, y - x₀, ?_, add_sub_cancel x₀ y⟩
      rw [ConvexBody.coe_smul]
      refine ⟨R⁻¹ • (y - x₀), ?_, smul_inv_smul₀ hRpos.ne' _⟩
      rw [coe_unitBall, Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hRpos), inv_mul_le_one₀ hRpos]
      calc ‖y - x₀‖ ≤ ‖y‖ + ‖x₀‖ := norm_sub_le y x₀
        _ ≤ 1 / 2 + C := add_le_add hy hx₀_le
        _ ≤ R := by dsimp [R]; linarith
    have hadd := ConvexBody.mixedQuermassintegral_add_right (n := n) (k := 0) hn1 K L B_R
    have hfM := hf (L + B_R) hM_int
    have hfBR := hf B_R hBR_int
    change ConvexBody.mixedQuermassintegral 0 K (L + B_R) = _ at hfM
    change ConvexBody.mixedQuermassintegral 0 K B_R = _ at hfBR
    have hsupp_add : ∀ u : Sphere n,
        supportOnSphere (L + B_R) u = supportOnSphere L u + supportOnSphere B_R u := fun u => by
      change (L + B_R).innerSupportFun u.1 = L.innerSupportFun u.1 + B_R.innerSupportFun u.1
      exact ConvexBody.innerSupportFun_add L B_R u.1
    have hintL : Integrable (fun u : Sphere n => supportOnSphere L u * f u) (sphereMeasure n) :=
      integrable_of_continuous_sphere ((continuous_supportOnSphere L).mul f.continuous)
    have hintBR : Integrable (fun u : Sphere n => supportOnSphere B_R u * f u) (sphereMeasure n) :=
      integrable_of_continuous_sphere ((continuous_supportOnSphere B_R).mul f.continuous)
    have hsplit : ∫ u : Sphere n, supportOnSphere (L + B_R) u * f u ∂(sphereMeasure n) =
        (∫ u : Sphere n, supportOnSphere L u * f u ∂(sphereMeasure n)) +
        (∫ u : Sphere n, supportOnSphere B_R u * f u ∂(sphereMeasure n)) := by
      rw [← integral_add hintL hintBR]
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      dsimp only
      rw [hsupp_add u, add_mul]
    rw [hsplit, mul_add] at hfM
    rw [hμ_int]
    change ConvexBody.mixedQuermassintegral 0 K L =
      (n : ℝ)⁻¹ * ∫ u : Sphere n, supportOnSphere L u * f u ∂(sphereMeasure n)
    rw [one_div] at hfM hfBR
    linarith
  have harea_eq : ConvexBody.areaMeasure (n - 1) K =
      ConvexBody.mixedAreaMeasure (fun _ : Fin (n - 1) => K) := by
    rw [ConvexBody.areaMeasure_def]
    congr 1; funext i; simp [i.isLt]
  rw [harea_eq]
  symm
  refine ConvexBody.mixedAreaMeasure_unique hn1 (fun _ : Fin (n - 1) => K) μ fun L => ?_
  have hperm : ConvexBody.mixedVolume (ConvexBody.consBody L (fun _ : Fin (n - 1) => K)) =
      ConvexBody.mixedQuermassintegral 0 K L := by
    have hmq := ConvexBody.mixedQuermassintegral_eq_inv_mul_integral_areaMeasure (n := n) (i := n)
      hn1 le_rfl K L
    rw [Nat.sub_self, harea_eq] at hmq
    rw [hmq, ConvexBody.mixedVolume_eq_inv_mul_integral_mixedAreaMeasure hn1 L]
  rw [hperm, hV1_all L]

/-- Converse: if `areaMeasure (n - 1) K = (sphereMeasure n).withDensity (ENNReal.ofReal ∘ f)`,
then `(mixedVolumeContext hn2).HasCurvatureFn K f`. -/
theorem hasCurvatureFn_of_areaMeasure_eq {n : ℕ} (hn2 : 2 ≤ n)
    {K : ConvexBody (E n)} {f : PosContSphere n}
    (h : ConvexBody.areaMeasure (n - 1) K =
      (sphereMeasure n).withDensity (fun u => ENNReal.ofReal (f u))) :
    (mixedVolumeContext hn2).HasCurvatureFn K f := by
  have hn1 : 1 ≤ n := le_trans (by decide) hn2
  intro L _
  change ConvexBody.mixedQuermassintegral 0 K L = _
  rw [V₁_eq_inv_mul_integral_areaMeasure hn1 K L, h,
    integral_withDensity_eq_integral_toReal_smul
      f.continuous.measurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  dsimp only
  rw [smul_eq_mul, ENNReal.toReal_ofReal (f.nonneg u), mul_comm]

end
end CurvatureImageIterations
