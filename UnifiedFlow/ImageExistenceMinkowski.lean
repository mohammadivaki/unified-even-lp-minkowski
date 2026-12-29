/-
Adapted from M. N. Ivaki's Lean formalization of Iterations of curvature images,
ConvexGeometry/MinkowskiExistence and ConvexGeometry/MixedVolumeBridge.
https://github.com/mohammadivaki/curvature-image-iterations/tree/227beb432bfb0c299e064e6afa2874f45d234097/CurvatureImageIterations/ConvexGeometry
-/
module

public import CurvatureImageIterations.ConvexGeometry.MixedVolumeBridge
public import PaperLib.Geometry.Convex.LpMinkowski.SurfaceArea
public import PaperLib.Geometry.Convex.MixedVolume.CauchyProjection
public import PaperLib.Geometry.Convex.Blaschke
public import TauCeti.Analysis.Convex.Measure
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

import all PaperLib.Geometry.Convex.MixedVolume.MixedAreaMeasure
import all PaperLib.Geometry.Convex.SupportFunction

/-! # The surface area measure of a convex body

We maximize volume subject to the integral constraint on the support
function. Aleksandrov's variational formula identifies the prescribed
density after rescaling the maximizer.
-/

@[expose] public section
open scoped RealInnerProductSpace Pointwise Topology ENNReal NNReal
open Set Metric Filter MeasureTheory

open CurvatureImageIterations
namespace UnifiedFlow.Image

noncomputable section

/-! ### Positive-part spherical cosine integral and uniform diameter bound -/

/-- For any `x ∈ ℝⁿ`, `∫_{𝕊ⁿ⁻¹} max(⟪x, u⟫, 0) dσ(u) = κ_{n-1} ‖x‖`. -/
theorem integral_max_inner_zero_toSphere {n : ℕ} (x : E n) :
    ∫ u : Sphere n, max ⟪x, u.1⟫ 0 ∂(sphereMeasure n) =
      ConvexBody.unitBallVol (n - 1) * ‖x‖ := by
  let f : Sphere n → ℝ := fun u => max ⟪x, u.1⟫ 0
  have hf_cont : Continuous f :=
    (Continuous.inner (𝕜 := ℝ) continuous_const continuous_subtypeVal).max continuous_const
  have hf_int : Integrable f (sphereMeasure n) := integrable_of_continuous_sphere hf_cont
  have hf_anti : ∫ u : Sphere n, f (antipode n u) ∂(sphereMeasure n) =
      ∫ u : Sphere n, f u ∂(sphereMeasure n) :=
    (measurePreserving_antipode n).integral_comp (antipode n).measurableEmbedding f
  have hf_anti_int : Integrable (fun u : Sphere n => f (antipode n u)) (sphereMeasure n) :=
    integrable_of_continuous_sphere (hf_cont.comp (antipode n).continuous)
  have hsum : (fun u : Sphere n => f u + f (antipode n u)) =
      fun u : Sphere n => |⟪u.1, x⟫| := by
    funext u
    dsimp only [f]
    change max ⟪x, u.1⟫ 0 + max ⟪x, -u.1⟫ 0 = |⟪u.1, x⟫|
    rw [inner_neg_right, real_inner_comm u.1 x]
    rcases le_total 0 ⟪u.1, x⟫ with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), add_zero, abs_of_nonneg h]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_add, abs_of_nonpos h]
  have h2 : (2 : ℝ) * ∫ u : Sphere n, f u ∂(sphereMeasure n) =
      2 * ConvexBody.unitBallVol (n - 1) * ‖x‖ := by
    calc (2 : ℝ) * ∫ u : Sphere n, f u ∂(sphereMeasure n)
        = (∫ u : Sphere n, f u ∂(sphereMeasure n)) +
          (∫ u : Sphere n, f (antipode n u) ∂(sphereMeasure n)) := by rw [hf_anti]; ring
      _ = ∫ u : Sphere n, (f u + f (antipode n u)) ∂(sphereMeasure n) :=
          (integral_add hf_int hf_anti_int).symm
      _ = ∫ u : Sphere n, |⟪u.1, x⟫| ∂(sphereMeasure n) := by rw [hsum]
      _ = 2 * ConvexBody.unitBallVol (n - 1) * ‖x‖ := ConvexBody.integral_abs_inner_toSphere x
  linarith

/-- Uniform ball inclusion from `0 ∈ K`, `g ≥ m > 0`, and `∫ h_K g dσ ≤ B`. -/
lemma subset_closedBall_of_zero_mem_integral_le {n : ℕ} {g : PosContSphere n} {m B : ℝ}
    (hm : 0 < m) (hg_ge : ∀ u : Sphere n, m ≤ g u)
    {K : ConvexBody (E n)} (h0 : (0 : E n) ∈ K)
    (hint : ∫ u : Sphere n, supportOnSphere K u * g u ∂(sphereMeasure n) ≤ B) :
    (K : Set (E n)) ⊆ Metric.closedBall (0 : E n) (B / (m * ConvexBody.unitBallVol (n - 1))) := by
  have hκ : 0 < ConvexBody.unitBallVol (n - 1) := ConvexBody.unitBallVol_pos (n - 1)
  have hmκ : 0 < m * ConvexBody.unitBallVol (n - 1) := mul_pos hm hκ
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right, le_div_iff₀ hmκ, mul_comm]
  have hpt : ∀ u : Sphere n, m * max ⟪x, u.1⟫ 0 ≤ supportOnSphere K u * g u := by
    intro u
    have h0le : 0 ≤ supportOnSphere K u := by
      have := inner_le_supportFn h0 u.1; rwa [inner_zero_left] at this
    have hxle : ⟪x, u.1⟫ ≤ supportOnSphere K u := inner_le_supportFn hx u.1
    have hmax : max ⟪x, u.1⟫ 0 ≤ supportOnSphere K u := max_le hxle h0le
    calc m * max ⟪x, u.1⟫ 0
        ≤ g u * max ⟪x, u.1⟫ 0 := mul_le_mul_of_nonneg_right (hg_ge u) (le_max_right _ _)
      _ ≤ g u * supportOnSphere K u := mul_le_mul_of_nonneg_left hmax (g.nonneg u)
      _ = supportOnSphere K u * g u := mul_comm _ _
  have h1 : Integrable (fun u : Sphere n => m * max ⟪x, u.1⟫ 0) (sphereMeasure n) :=
    integrable_of_continuous_sphere (continuous_const.mul
      ((Continuous.inner (𝕜 := ℝ) continuous_const continuous_subtypeVal).max continuous_const))
  have h2 : Integrable (fun u : Sphere n => supportOnSphere K u * g u) (sphereMeasure n) :=
    integrable_of_continuous_sphere ((continuous_supportOnSphere K).mul g.continuous)
  have hle := integral_mono h1 h2 hpt
  rw [integral_const_mul, integral_max_inner_zero_toSphere x] at hle
  linarith

/-- Homogeneity of the surface area measure under dilations. -/
theorem areaMeasure_top_smul {n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc : 0 ≤ c) (K : ConvexBody (E n)) :
    ConvexBody.areaMeasure (n - 1) (c • K) =
      ENNReal.ofReal (c ^ (n - 1)) • ConvexBody.areaMeasure (n - 1) K := by
  have harea (M : ConvexBody (E n)) : ConvexBody.areaMeasure (n - 1) M =
      ConvexBody.mixedAreaMeasure (fun _ : Fin (n - 1) => M) := by
    rw [ConvexBody.areaMeasure_def]
    congr 1; funext i; simp [i.isLt]
  rw [harea, harea]
  have : IsFiniteMeasure (ENNReal.ofReal (c ^ (n - 1)) •
      ConvexBody.mixedAreaMeasure (fun _ : Fin (n - 1) => K)) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  symm
  refine ConvexBody.mixedAreaMeasure_unique hn (fun _ : Fin (n - 1) => c • K) _ fun L => ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (pow_nonneg hc (n - 1)), smul_eq_mul,
    ← mul_assoc, mul_comm (n : ℝ)⁻¹ _, mul_assoc,
    ← ConvexBody.mixedVolume_eq_inv_mul_integral_mixedAreaMeasure hn L]
  have hsmul : ConvexBody.consBody L (fun _ : Fin (n - 1) => c • K) =
      fun r : Fin n => (if r.val = 0 then (1 : ℝ) else c) •
        ConvexBody.consBody L (fun _ : Fin (n - 1) => K) r := by
    funext r
    rcases r with ⟨_ | m, hm⟩
    · simp
    · simp [ConvexBody.consBody_def]
  rw [hsmul, ConvexBody.mixedVolume_smul _ (fun r => by split_ifs <;> linarith)]
  congr 1
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  congr 1
  have hcard : (Finset.univ.filter fun r : Fin n => ¬ r.val = 0).card = n - 1 := by
    have hbij : (Finset.univ.filter fun r : Fin n => ¬ r.val = 0).card =
        (Finset.univ : Finset (Fin (n - 1))).card :=
      Finset.card_bij (fun r hr => ⟨r.val - 1, by
          have := (Finset.mem_filter.mp hr).2
          have := r.isLt
          omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun r₁ hr₁ r₂ hr₂ h => Fin.ext (by
          have h1 := (Finset.mem_filter.mp hr₁).2
          have h2 := (Finset.mem_filter.mp hr₂).2
          have hv := congrArg Fin.val h; dsimp at hv; omega))
        (fun j _ => ⟨⟨j.val + 1, by have := j.isLt; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.succ_ne_zero j.val⟩,
          Fin.ext (Nat.add_sub_cancel j.val 1)⟩)
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  exact hcard

/-! ### Minkowski's Existence Theorem -/

/-- **Minkowski's Existence Theorem** (`2 ≤ n`):
for every positive continuous function `g ∈ C⁺(𝕊ⁿ⁻¹)` with `∫_{𝕊ⁿ⁻¹} g(u) • u dσ(u) = 0`,
there exists a convex body `M ∈ 𝒦_o` whose curvature function is `g`, i.e.
`(mixedVolumeContext hn2).HasCurvatureFn M g`. -/
theorem minkowski_existence {n : ℕ} (hn2 : 2 ≤ n) (g : PosContSphere n)
    (hcent : ∫ u : Sphere n, g u • u.1 ∂(sphereMeasure n) = 0) :
    ∃ M : ConvexBody (E n), HasOriginInInterior M ∧
      (mixedVolumeContext hn2).HasCurvatureFn M g := by
  have hn1 : 1 ≤ n := le_trans (by decide) hn2
  have hn0 : 0 < n := Nat.lt_of_lt_of_le (by decide) hn2
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn2; linarith
  obtain ⟨m, M_g, hm_pos, hg_bounds⟩ := g.exists_bounds hn0
  have hκ_pos : 0 < ConvexBody.unitBallVol (n - 1) := ConvexBody.unitBallVol_pos (n - 1)
  -- Constraint set `ℱ = {K | 0 ∈ K ∧ ∫ h_K g dσ ≤ n}`.
  let I : ConvexBody (E n) → ℝ :=
    fun K => ∫ u : Sphere n, supportOnSphere K u * g u ∂(sphereMeasure n)
  let ℱ : Set (ConvexBody (E n)) := {K | (0 : E n) ∈ K ∧ I K ≤ (n : ℝ)}
  -- Continuity of `I : ConvexBody (E n) → ℝ`.
  have hIg_pos : 0 < ∫ u : Sphere n, g u ∂(sphereMeasure n) :=
    integral_pos_of_pos_cont hn0 g.continuous g.pos
  have hI_cont : Continuous I := by
    have hlip : LipschitzWith ⟨∫ u : Sphere n, g u ∂(sphereMeasure n), hIg_pos.le⟩ I := by
      refine LipschitzWith.of_dist_le_mul fun K L => ?_
      rw [Real.dist_eq]
      have h1 : Integrable (fun u : Sphere n => supportOnSphere K u * g u) (sphereMeasure n) :=
        integrable_of_continuous_sphere ((continuous_supportOnSphere K).mul g.continuous)
      have h2 : Integrable (fun u : Sphere n => supportOnSphere L u * g u) (sphereMeasure n) :=
        integrable_of_continuous_sphere ((continuous_supportOnSphere L).mul g.continuous)
      change |∫ u, supportOnSphere K u * g u ∂(sphereMeasure n) -
          ∫ u, supportOnSphere L u * g u ∂(sphereMeasure n)| ≤ _
      rw [← integral_sub h1 h2]
      calc |∫ u, (supportOnSphere K u * g u - supportOnSphere L u * g u) ∂(sphereMeasure n)|
          ≤ ∫ u, |supportOnSphere K u * g u - supportOnSphere L u * g u| ∂(sphereMeasure n) :=
            abs_integral_le_integral_abs
        _ ≤ ∫ u, dist K L * g u ∂(sphereMeasure n) := by
            refine integral_mono
              (integrable_of_continuous_sphere
                (((continuous_supportOnSphere K).mul g.continuous).sub
                  ((continuous_supportOnSphere L).mul g.continuous)).abs)
              (integrable_of_continuous_sphere (continuous_const.mul g.continuous))
              fun u => ?_
            rw [← sub_mul, abs_mul, abs_of_pos (g.pos u)]
            exact mul_le_mul_of_nonneg_right (abs_supportOnSphere_sub_le_dist K L u) (g.nonneg u)
        _ = (∫ u : Sphere n, g u ∂(sphereMeasure n)) * dist K L := by
            rw [integral_const_mul, mul_comm]
    exact hlip.continuous
  -- Closedness and compactness of `ℱ`.
  have h0_closed : IsClosed {K : ConvexBody (E n) | (0 : E n) ∈ K} := by
    have heq : {K : ConvexBody (E n) | (0 : E n) ∈ K} =
        ⋂ u : Sphere n, {K : ConvexBody (E n) | 0 ≤ supportOnSphere K u} := by
      ext K
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      rw [mem_iff_forall_inner_le_supportOnSphere]
      simp [inner_zero_left]
    rw [heq]
    refine isClosed_iInter fun u => isClosed_le continuous_const ?_
    refine (LipschitzWith.of_dist_le_mul (K := 1) fun K L => ?_).continuous
    rw [Real.dist_eq, NNReal.coe_one, one_mul]
    exact abs_supportOnSphere_sub_le_dist K L u
  have hℱ_closed : IsClosed ℱ :=
    h0_closed.inter (isClosed_le hI_cont continuous_const)
  let R₀ : ℝ := (n : ℝ) / (m * ConvexBody.unitBallVol (n - 1))
  have hℱ_sub : ℱ ⊆ {K : ConvexBody (E n) | (K : Set (E n)) ⊆ Metric.closedBall (0 : E n) R₀} :=
    fun K hK => subset_closedBall_of_zero_mem_integral_le hm_pos (fun u => (hg_bounds u).1) hK.1 hK.2
  have hℱ_comp : IsCompact ℱ :=
    (ConvexBody.isCompact_setOf_subset (isCompact_closedBall (0 : E n) R₀)).of_isClosed_subset
      hℱ_closed hℱ_sub
  -- Nonemptiness of `ℱ` with a positive-volume witness `r₀ • unitBall n`.
  let r₀ : ℝ := (n : ℝ) / ∫ u : Sphere n, g u ∂(sphereMeasure n)
  have hr₀_pos : 0 < r₀ := div_pos hn_pos hIg_pos
  let B₀ : ConvexBody (E n) := r₀ • unitBall n
  have hB₀_mem : B₀ ∈ ℱ := by
    refine ⟨?_, ?_⟩
    · change (0 : E n) ∈ r₀ • (unitBall n : Set (E n))
      exact ⟨0, Metric.mem_closedBall_self zero_le_one, smul_zero r₀⟩
    · change ∫ u, supportOnSphere (r₀ • unitBall n) u * g u ∂(sphereMeasure n) ≤ (n : ℝ)
      have heq : (fun u : Sphere n => supportOnSphere (r₀ • unitBall n) u * g u) =
          fun u => r₀ * g u := by
        funext u
        rw [supportOnSphere_smul_body _ hr₀_pos.le, supportOnSphere_unitBall, mul_one]
      rw [heq, integral_const_mul]
      dsimp only [r₀]
      rw [div_mul_cancel₀ _ hIg_pos.ne']
  have hB₀_vol : 0 < vol B₀ :=
    vol_pos_of_hasOriginInInterior (hasOriginInInterior_smul hr₀_pos (hasOriginInInterior_unitBall n))
  -- Attain maximum of `vol` on compact `ℱ` at `K₀`.
  have hvol_cont : Continuous (vol (n := n)) := ConvexBody.continuous_volume_real
  obtain ⟨K₀, hK₀_mem, hK₀_max⟩ := hℱ_comp.exists_isMaxOn ⟨B₀, hB₀_mem⟩ hvol_cont.continuousOn
  have hK₀_vol_pos : 0 < vol K₀ := hB₀_vol.trans_le (hK₀_max hB₀_mem)
  -- `K₀` has nonempty interior because `vol K₀ > 0`.
  have hK₀_int : (interior (K₀ : Set (E n))).Nonempty := by
    have hv : 0 < (volume : Measure (E n)) (K₀ : Set (E n)) := pos_iff_ne_zero.mpr fun h0 => by
      rw [vol, measureReal_def, h0, ENNReal.toReal_zero] at hK₀_vol_pos
      exact lt_irrefl 0 hK₀_vol_pos
    exact K₀.convex.addHaar_pos_iff_interior_nonempty.mp hv
  obtain ⟨x₀, hx₀⟩ := hK₀_int
  -- Translate `K₀` to `K₁ = translate K₀ (-x₀)` so `0 ∈ interior K₁`, preserving `ℱ` and `vol`.
  let K₁ : ConvexBody (E n) := translate K₀ (-x₀)
  have hK₁_int : HasOriginInInterior K₁ := hasOriginInInterior_translate_neg hx₀
  have hI_translate : ∀ (K : ConvexBody (E n)) (v : E n), I (translate K v) = I K := by
    intro K v
    dsimp only [I]
    have htr : (fun u : Sphere n => supportOnSphere (translate K v) u * g u) =
        fun u => supportOnSphere K u * g u + ⟪v, g u • u.1⟫ := by
      funext u
      change supportFn (translate K v) u.1 * g u = supportFn K u.1 * g u + ⟪v, g u • u.1⟫
      rw [supportFn_translate, add_mul, real_inner_smul_right]
      ring
    have hint1 : Integrable (fun u : Sphere n => supportOnSphere K u * g u) (sphereMeasure n) :=
      integrable_of_continuous_sphere ((continuous_supportOnSphere K).mul g.continuous)
    have hint_vec : Integrable (fun u : Sphere n => g u • u.1) (sphereMeasure n) := by
      have : CompactSpace (Sphere n) := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
      exact (g.continuous.smul continuous_subtypeVal).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hlin : ∫ u : Sphere n, ⟪v, g u • u.1⟫ ∂(sphereMeasure n) = 0 := by
      change ∫ u, innerSL ℝ v (g u • u.1) ∂(sphereMeasure n) = 0
      rw [ContinuousLinearMap.integral_comp_comm (innerSL ℝ v) hint_vec, hcent, map_zero]
    have hint2 : Integrable (fun u : Sphere n => ⟪v, g u • u.1⟫) (sphereMeasure n) :=
      (innerSL ℝ v).integrable_comp hint_vec
    rw [htr, integral_add hint1 hint2, hlin, add_zero]
  have hK₁_mem : K₁ ∈ ℱ := ⟨interior_subset hK₁_int, by rw [hI_translate]; exact hK₀_mem.2⟩
  have hK₁_vol : vol K₁ = vol K₀ := vol_translate K₀ (-x₀)
  have hK₁_vol_pos : 0 < vol K₁ := hK₁_vol.symm ▸ hK₀_vol_pos
  have hK₁_max : ∀ K ∈ ℱ, vol K ≤ vol K₁ := fun K hK => hK₁_vol.symm ▸ hK₀_max hK
  -- Furthermore `I K₁ = n` (otherwise scaling up strictly increases volume).
  have hIK₁_pos : 0 < I K₁ :=
    integral_pos_of_pos_cont hn0 ((continuous_supportOnSphere K₁).mul g.continuous)
      fun u => mul_pos (supportOnSphere_pos_of_hasOriginInInterior hK₁_int u) (g.pos u)
  have hIK₁_eq : I K₁ = (n : ℝ) := by
    refine le_antisymm hK₁_mem.2 ?_
    by_contra hlt
    push Not at hlt
    let c : ℝ := (n : ℝ) / I K₁
    have hc1 : 1 < c := (one_lt_div hIK₁_pos).mpr hlt
    have hc0 : 0 < c := zero_lt_one.trans hc1
    have hcK₁_mem : c • K₁ ∈ ℱ := by
      refine ⟨?_, ?_⟩
      · exact interior_subset (hasOriginInInterior_smul hc0 hK₁_int)
      · change ∫ u, supportOnSphere (c • K₁) u * g u ∂(sphereMeasure n) ≤ (n : ℝ)
        have heq : (fun u : Sphere n => supportOnSphere (c • K₁) u * g u) =
            fun u => c * (supportOnSphere K₁ u * g u) := by
          funext u
          rw [supportOnSphere_smul_body _ hc0.le]; ring
        rw [heq, integral_const_mul]
        change c * I K₁ ≤ (n : ℝ)
        dsimp only [c]
        rw [div_mul_cancel₀ _ hIK₁_pos.ne']
    have hle := hK₁_max (c • K₁) hcK₁_mem
    rw [vol_smul_of_nonneg hc0.le] at hle
    have hcn : 1 < c ^ n := one_lt_pow₀ hc1 hn0.ne'
    nlinarith
  -- First-order optimality via Aleksandrov's variational lemma (`Convex.hasDerivAt_volumeReal_wulffShape`).
  have hvar : ∀ ψ : Sphere n → ℝ, Continuous ψ →
      ∫ u : Sphere n, ψ u ∂(ConvexBody.areaMeasure (n - 1) K₁) =
        vol K₁ * ∫ u : Sphere n, ψ u * g u ∂(sphereMeasure n) := by
    intro ψ hψ
    obtain ⟨a, _, ha_pos, hK₁_bnds⟩ := exists_bounds_supportOnSphere hK₁_int
    have : CompactSpace (Sphere n) := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
    have hne : (Set.univ : Set (Sphere n)).Nonempty := by
      let e0 : E n := EuclideanSpace.single ⟨0, hn0⟩ 1
      have hnorm : ‖e0‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [e0]
      exact ⟨⟨e0, mem_sphere_zero_iff_norm.mpr hnorm⟩, Set.mem_univ _⟩
    obtain ⟨u_max, _, hu_max⟩ := isCompact_univ.exists_isMaxOn hne hψ.abs.continuousOn
    let Mψ : ℝ := |ψ u_max| + 1
    have hMψ_pos : 0 < Mψ := by positivity
    have hψ_bdd : ∀ u : Sphere n, |ψ u| ≤ Mψ := fun u =>
      (hu_max (Set.mem_univ u)).trans (by dsimp [Mψ]; linarith)
    let J : ℝ := ∫ u : Sphere n, ψ u * g u ∂(sphereMeasure n)
    let denom : ℝ → ℝ := fun t => (n : ℝ) + t * J
    let lam : ℝ → ℝ := fun t => (n : ℝ) / denom t
    let Wvol : ℝ → ℝ := fun t =>
      (volume : Measure (E n)).real
        (Convex.wulffShape (fun u : Sphere n => K₁.innerSupportFun u.1 + t * ψ u))
    let F : ℝ → ℝ := fun t => (lam t) ^ n * Wvol t
    -- Derivative of `F` at `0`.
    have hden_deriv : HasDerivAt denom J 0 := by
      have h1 := ((hasDerivAt_id (0 : ℝ)).mul_const J).const_add (n : ℝ)
      simpa only [id_eq, one_mul] using h1
    have hden0 : denom 0 = (n : ℝ) := by simp [denom]
    have hlam_deriv : HasDerivAt lam (-(J / (n : ℝ))) 0 := by
      have hdiv := (hasDerivAt_const (0 : ℝ) (n : ℝ)).div hden_deriv (by rw [hden0]; exact hn_pos.ne')
      refine hdiv.congr_deriv ?_
      rw [hden0]; field_simp [hn_pos.ne']; ring
    have hlam0 : lam 0 = 1 := by simp [lam, denom, div_self hn_pos.ne']
    have hlam_pow_deriv : HasDerivAt (fun t => (lam t) ^ n) (-J) 0 := by
      have hp := hlam_deriv.pow n
      refine hp.congr_deriv ?_
      rw [hlam0, one_pow, mul_one]
      field_simp [hn_pos.ne']
    have hWvol_deriv : HasDerivAt Wvol
        (∫ u : Sphere n, ψ u ∂(ConvexBody.areaMeasure (n - 1) K₁)) 0 := by
      have h1 := Convex.hasDerivAt_volumeReal_wulffShape K₁ hK₁_int hψ
      rwa [Convex.lpSurfaceAreaMeasure_one_eq_areaMeasure hn1 K₁ hK₁_int] at h1
    have hWvol0 : Wvol 0 = vol K₁ := by
      dsimp only [Wvol, vol]
      congr 1
      have hfun : (fun u : Sphere n => K₁.innerSupportFun u.1 + (0 : ℝ) * ψ u) =
          fun u : Sphere n => K₁.innerSupportFun u.1 := by funext u; simp
      rw [hfun]
      exact Convex.wulffShape_innerSupportFun_eq K₁
    have hF_deriv : HasDerivAt F
        ((-J) * vol K₁ + ∫ u : Sphere n, ψ u ∂(ConvexBody.areaMeasure (n - 1) K₁)) 0 := by
      have hprod := hlam_pow_deriv.mul hWvol_deriv
      refine hprod.congr_deriv ?_
      rw [hlam0, one_pow, one_mul, hWvol0]
    -- Show `IsLocalMax F 0`: for `|t|` small, `lam t • W_t ∈ ℱ`, hence `F t ≤ vol K₁ = F 0`.
    have hF0 : F 0 = vol K₁ := by simp [F, hlam0, hWvol0]
    have hδ_pos : 0 < min (a / (2 * Mψ)) ((n : ℝ) / (2 * (|J| + 1))) :=
      lt_min (div_pos ha_pos (by positivity)) (div_pos hn_pos (by positivity))
    have hloc_max : IsLocalMax F 0 := by
      rw [IsLocalMax, IsMaxFilter]
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ_pos] with t ht
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
      have ht1 : |t| < a / (2 * Mψ) := lt_of_lt_of_le ht (min_le_left _ _)
      have ht2 : |t| < (n : ℝ) / (2 * (|J| + 1)) := lt_of_lt_of_le ht (min_le_right _ _)
      have hpos_ft : ∀ u : Sphere n, 0 < K₁.innerSupportFun u.1 + t * ψ u := by
        intro u
        have h1 : a ≤ K₁.innerSupportFun u.1 := (hK₁_bnds u).1
        have h2 : |t * ψ u| ≤ |t| * Mψ := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hψ_bdd u) (abs_nonneg t)
        have h3 : |t| * Mψ < a / 2 := by
          have := (lt_div_iff₀ (by positivity : 0 < 2 * Mψ)).mp ht1
          linarith
        linarith [(abs_le.mp (h2.trans h3.le)).1]
      have hden_pos : 0 < denom t := by
        have h1 : |t * J| ≤ |t| * (|J| + 1) := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg t)
        have h2 : |t| * (|J| + 1) < (n : ℝ) / 2 := by
          have := (lt_div_iff₀ (by positivity : 0 < 2 * (|J| + 1))).mp ht2
          linarith
        dsimp only [denom]
        linarith [(abs_le.mp (h1.trans h2.le)).1]
      have hlam_pos : 0 < lam t := div_pos hn_pos hden_pos
      let ft : C(Sphere n, ℝ) :=
        ⟨fun u => K₁.innerSupportFun u.1 + t * ψ u,
          (continuous_supportOnSphere K₁).add (continuous_const.mul hψ)⟩
      let Wt : ConvexBody (E n) := Convex.wulffShapeBody ft hpos_ft
      have hWt_int : HasOriginInInterior Wt := Convex.zero_mem_interior_wulffShapeBody ft hpos_ft
      have hlamWt_mem : lam t • Wt ∈ ℱ := by
        refine ⟨interior_subset (hasOriginInInterior_smul hlam_pos hWt_int), ?_⟩
        change ∫ u, supportOnSphere (lam t • Wt) u * g u ∂(sphereMeasure n) ≤ (n : ℝ)
        have hpt : ∀ u : Sphere n,
            supportOnSphere (lam t • Wt) u * g u ≤
              lam t * (supportOnSphere K₁ u * g u + t * (ψ u * g u)) := by
          intro u
          rw [supportOnSphere_smul_body _ hlam_pos.le]
          have hwle : supportOnSphere Wt u ≤ ft u :=
            Convex.innerSupportFun_wulffShapeBody_le ft hpos_ft u
          calc lam t * supportOnSphere Wt u * g u
              = lam t * (supportOnSphere Wt u * g u) := by ring
            _ ≤ lam t * (ft u * g u) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right hwle (g.nonneg u)) hlam_pos.le
            _ = lam t * (supportOnSphere K₁ u * g u + t * (ψ u * g u)) := by
                change lam t * ((supportOnSphere K₁ u + t * ψ u) * g u) = _; ring
        have hint_lhs : Integrable (fun u : Sphere n =>
            supportOnSphere (lam t • Wt) u * g u) (sphereMeasure n) :=
          integrable_of_continuous_sphere ((continuous_supportOnSphere _).mul g.continuous)
        have hint_rhs1 : Integrable (fun u : Sphere n => supportOnSphere K₁ u * g u) (sphereMeasure n) :=
          integrable_of_continuous_sphere ((continuous_supportOnSphere K₁).mul g.continuous)
        have hint_rhs2 : Integrable (fun u : Sphere n => t * (ψ u * g u)) (sphereMeasure n) :=
          integrable_of_continuous_sphere (continuous_const.mul (hψ.mul g.continuous))
        calc ∫ u, supportOnSphere (lam t • Wt) u * g u ∂(sphereMeasure n)
            ≤ ∫ u, lam t * (supportOnSphere K₁ u * g u + t * (ψ u * g u)) ∂(sphereMeasure n) :=
              integral_mono hint_lhs ((hint_rhs1.add hint_rhs2).const_mul (lam t)) hpt
          _ = lam t * (I K₁ + t * J) := by
              rw [integral_const_mul, integral_add hint_rhs1 hint_rhs2, integral_const_mul]
          _ = (n : ℝ) := by
              rw [hIK₁_eq]; dsimp only [lam, denom]; exact div_mul_cancel₀ _ hden_pos.ne'
      have hle := hK₁_max (lam t • Wt) hlamWt_mem
      rw [vol_smul_of_nonneg hlam_pos.le] at hle
      have hWt_coe : (Wt : Set (E n)) =
          Convex.wulffShape (fun u : Sphere n => K₁.innerSupportFun u.1 + t * ψ u) := rfl
      simpa only [F, Wvol, hF0, vol, hWt_coe] using hle
    have hzero := hloc_max.hasDerivAt_eq_zero hF_deriv
    linarith
  -- Rescale `K₁` by `c = (vol K₁)^{-1 / (n - 1)}` so `areaMeasure (n - 1) M = g dσ`.
  let c : ℝ := (vol K₁) ^ (-((1 : ℝ) / ((n : ℝ) - 1)))
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hK₁_vol_pos _
  have hc_pow : c ^ (n - 1) = (vol K₁)⁻¹ := by
    rw [← Real.rpow_natCast c (n - 1), show c = (vol K₁) ^ (-((1 : ℝ) / ((n : ℝ) - 1))) from rfl,
      ← Real.rpow_mul hK₁_vol_pos.le, Nat.cast_sub hn1, Nat.cast_one]
    have hexp : -((1 : ℝ) / ((n : ℝ) - 1)) * ((n : ℝ) - 1) = -1 := by
      field_simp [hn1_pos.ne']
    rw [hexp, Real.rpow_neg_one]
  let M : ConvexBody (E n) := c • K₁
  refine ⟨M, hasOriginInInterior_smul hc_pos hK₁_int, fun L _ => ?_⟩
  change ConvexBody.mixedQuermassintegral 0 M L = _
  rw [V₁_eq_inv_mul_integral_areaMeasure hn1 M L, areaMeasure_top_smul hn1 hc_pos.le K₁,
    integral_smul_measure, ENNReal.toReal_ofReal (pow_nonneg hc_pos.le (n - 1)), smul_eq_mul,
    hc_pow, hvar (supportOnSphere L) (continuous_supportOnSphere L)]
  congr 1
  rw [← mul_assoc, inv_mul_cancel₀ hK₁_vol_pos.ne', one_mul]

end
end UnifiedFlow.Image
