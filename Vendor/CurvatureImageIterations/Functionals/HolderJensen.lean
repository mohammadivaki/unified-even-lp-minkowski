module

public import CurvatureImageIterations.ConvexGeometry.VolumeAndBlaschke
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-!
# Functionals `𝒜_p^φ`, `ℬ_p^φ`, `Ω_p^φ` and Hölder / Jensen Inequalities

This module formalizes Definition 3.4 and proves equations (3.4) and (3.5) (as well as the
Introduction's affine surface area identity and inequality for `p = -n, φ ≡ 1`) natively
from Mathlib's Hölder and Jensen inequalities:

* `PosContSphere n`: positive continuous functions `C⁺(𝕊ⁿ⁻¹)` and evenness predicate `C_e⁺(𝕊ⁿ⁻¹)`.
* `thetaMeasure φ`: probability measure `dθ = (φ⁻¹ / ∫ φ⁻¹ dσ) dσ` on `𝕊ⁿ⁻¹`.
* `functionalA`, `functionalB`, `functionalOmega`, `affineSurfaceArea` (Definition 3.4).
* `key_identity`: Eq. (3.4), `ℬ_p^φ(Λ_p^φ K) = n^n (V(K) / V(Λ_p^φ K))^{n-1} 𝒜_p^φ(K)` for all `p ≠ 1`.
* `holder_jensen_le`: Eq. (3.5) for `p < 1` (`p < 0`, `p = 0`, `0 < p < 1`).
* `holder_ge`: Eq. (3.5) for `p > 1`.
* `affineSurfaceArea_image_pow` and `affineSurfaceArea_pow_le` (Introduction, `p = -n, φ ≡ 1`).
* Upper-bound and comparison lemmas used in Lemma 3.5 and Section 4, including the `p = 0`
  Jensen + Blaschke–Santaló estimate (with the corrected `h_{L - s}` in place of the
  harmless `h_{L^s}` typo in the proof of Lemma 3.5 of arXiv:1911.04534v2).
-/

open scoped RealInnerProductSpace Pointwise Topology ENNReal NNReal
open Set Metric Filter MeasureTheory

namespace CurvatureImageIterations

noncomputable section

/-! ### Positive continuous functions on `𝕊ⁿ⁻¹` -/

/-- A positive continuous function `φ ∈ C⁺(𝕊ⁿ⁻¹)`. -/
structure PosContSphere (n : ℕ) where
  toFun : Sphere n → ℝ
  continuous' : Continuous toFun
  pos' : ∀ u : Sphere n, 0 < toFun u

instance {n : ℕ} : CoeFun (PosContSphere n) (fun _ => Sphere n → ℝ) where
  coe := PosContSphere.toFun

namespace PosContSphere

@[simp]
theorem coe_mk {n : ℕ} (f : Sphere n → ℝ) (hc : Continuous f) (hp : ∀ u, 0 < f u) (u : Sphere n) :
    (⟨f, hc, hp⟩ : PosContSphere n) u = f u := rfl

theorem continuous {n : ℕ} (φ : PosContSphere n) : Continuous φ := φ.continuous'
theorem pos {n : ℕ} (φ : PosContSphere n) (u : Sphere n) : 0 < φ u := φ.pos' u
theorem nonneg {n : ℕ} (φ : PosContSphere n) (u : Sphere n) : 0 ≤ φ u := (φ.pos u).le
theorem ne_zero {n : ℕ} (φ : PosContSphere n) (u : Sphere n) : φ u ≠ 0 := (φ.pos u).ne'

/-- Constant function `1 ∈ C⁺(𝕊ⁿ⁻¹)`. -/
def one (n : ℕ) : PosContSphere n where
  toFun _ := 1
  continuous' := continuous_const
  pos' _ := one_pos

@[simp]
theorem one_apply {n : ℕ} (u : Sphere n) : PosContSphere.one n u = 1 := rfl

/-- Constant positive function `c ∈ C⁺(𝕊ⁿ⁻¹)`. -/
def const (n : ℕ) {c : ℝ} (hc : 0 < c) : PosContSphere n where
  toFun _ := c
  continuous' := continuous_const
  pos' _ := hc

@[simp]
theorem const_apply {n : ℕ} {c : ℝ} (hc : 0 < c) (u : Sphere n) :
    PosContSphere.const n hc u = c := rfl

/-- Evenness predicate `φ ∈ C_e⁺(𝕊ⁿ⁻¹)`: `φ(-u) = φ(u)`. -/
def IsEven {n : ℕ} (φ : PosContSphere n) : Prop :=
  ∀ u : Sphere n, φ (antipode n u) = φ u

theorem isEven_one (n : ℕ) : (PosContSphere.one n).IsEven := fun _ => rfl

/-- Uniform positive lower and upper bounds for `φ ∈ C⁺(𝕊ⁿ⁻¹)` when `n > 0`. -/
theorem exists_bounds {n : ℕ} (hn : 0 < n) (φ : PosContSphere n) :
    ∃ m M : ℝ, 0 < m ∧ ∀ u : Sphere n, m ≤ φ u ∧ φ u ≤ M := by
  have : CompactSpace (Sphere n) := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have hne : (Set.univ : Set (Sphere n)).Nonempty := by
    let e0 : E n := EuclideanSpace.single ⟨0, hn⟩ 1
    have hnorm : ‖e0‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      simp [e0]
    exact ⟨⟨e0, mem_sphere_zero_iff_norm.mpr hnorm⟩, Set.mem_univ _⟩
  obtain ⟨u_min, _, hmin⟩ := isCompact_univ.exists_isMinOn hne φ.continuous.continuousOn
  obtain ⟨u_max, _, hmax⟩ := isCompact_univ.exists_isMaxOn hne φ.continuous.continuousOn
  exact ⟨φ u_min, φ u_max, φ.pos u_min, fun u => ⟨hmin (Set.mem_univ u), hmax (Set.mem_univ u)⟩⟩

/-- Support function of `K ∈ 𝒦_o` bundled as a `PosContSphere n`. -/
def ofSupport {n : ℕ} (K : ConvexBody (E n)) (hK : HasOriginInInterior K) : PosContSphere n where
  toFun := supportOnSphere K
  continuous' := continuous_supportOnSphere K
  pos' := supportOnSphere_pos_of_hasOriginInInterior hK

end PosContSphere

/-! ### Integration helpers on `𝕊ⁿ⁻¹`, real Hölder, and probability measure `dθ` -/

theorem integrable_of_continuous_sphere {n : ℕ} {g : Sphere n → ℝ} (hg : Continuous g) :
    Integrable g (sphereMeasure n) := by
  have : CompactSpace (Sphere n) := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  exact hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)

theorem integral_pos_of_pos_cont {n : ℕ} (hn : 0 < n) {g : Sphere n → ℝ}
    (hg_cont : Continuous g) (hg_pos : ∀ u : Sphere n, 0 < g u) :
    0 < ∫ u : Sphere n, g u ∂(sphereMeasure n) := by
  let φ : PosContSphere n := ⟨g, hg_cont, hg_pos⟩
  obtain ⟨m, _, hm, hbounds⟩ := φ.exists_bounds hn
  have hle : m * (sphereMeasure n).real Set.univ ≤ ∫ u : Sphere n, g u ∂(sphereMeasure n) := by
    have hconst : m * (sphereMeasure n).real Set.univ = ∫ _ : Sphere n, m ∂(sphereMeasure n) := by
      rw [integral_const, smul_eq_mul, mul_comm]
    rw [hconst]
    exact integral_mono (integrable_const m) (integrable_of_continuous_sphere hg_cont)
      fun u => (hbounds u).1
  exact (mul_pos hm (sphereMeasure_real_univ_pos hn)).trans_le hle

/-- Real Hölder's inequality for nonnegative continuous functions on `𝕊ⁿ⁻¹`. -/
theorem integral_mul_le_rpow_mul_rpow {n : ℕ} {r s : ℝ} (hrs : r.HolderConjugate s)
    {F G : Sphere n → ℝ}
    (hFc : Continuous F) (hFnn : ∀ u, 0 ≤ F u)
    (hGc : Continuous G) (hGnn : ∀ u, 0 ≤ G u) :
    ∫ u : Sphere n, F u * G u ∂(sphereMeasure n) ≤
      (∫ u : Sphere n, (F u) ^ r ∂(sphereMeasure n)) ^ (1 / r) *
      (∫ u : Sphere n, (G u) ^ s ∂(sphereMeasure n)) ^ (1 / s) := by
  have hr0 : 0 < r := hrs.pos
  have hs0 : 0 < s := hrs.symm.pos
  have hF_meas : AEMeasurable (fun u => ENNReal.ofReal (F u)) (sphereMeasure n) :=
    (ENNReal.continuous_ofReal.comp hFc).measurable.aemeasurable
  have hG_meas : AEMeasurable (fun u => ENNReal.ofReal (G u)) (sphereMeasure n) :=
    (ENNReal.continuous_ofReal.comp hGc).measurable.aemeasurable
  have hL := ENNReal.lintegral_mul_le_Lp_mul_Lq (sphereMeasure n) hrs hF_meas hG_meas
  have hFG_int : Integrable (fun u => F u * G u) (sphereMeasure n) :=
    integrable_of_continuous_sphere (hFc.mul hGc)
  have hFr_int : Integrable (fun u => (F u) ^ r) (sphereMeasure n) :=
    integrable_of_continuous_sphere (hFc.rpow_const fun _ => Or.inr hr0.le)
  have hGs_int : Integrable (fun u => (G u) ^ s) (sphereMeasure n) :=
    integrable_of_continuous_sphere (hGc.rpow_const fun _ => Or.inr hs0.le)
  have hLHS : ∫⁻ u, (fun u => ENNReal.ofReal (F u)) u * (fun u => ENNReal.ofReal (G u)) u
      ∂(sphereMeasure n) = ENNReal.ofReal (∫ u, F u * G u ∂(sphereMeasure n)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hFG_int
      (Eventually.of_forall fun u => mul_nonneg (hFnn u) (hGnn u))]
    refine lintegral_congr fun u => ?_
    rw [ENNReal.ofReal_mul (hFnn u)]
  have hR1 : (∫⁻ u, ENNReal.ofReal (F u) ^ r ∂(sphereMeasure n)) ^ (1 / r) =
      ENNReal.ofReal ((∫ u, (F u) ^ r ∂(sphereMeasure n)) ^ (1 / r)) := by
    have h1 : ∫⁻ u, ENNReal.ofReal (F u) ^ r ∂(sphereMeasure n) =
        ENNReal.ofReal (∫ u, (F u) ^ r ∂(sphereMeasure n)) := by
      rw [ofReal_integral_eq_lintegral_ofReal hFr_int
        (Eventually.of_forall fun u => Real.rpow_nonneg (hFnn u) r)]
      refine lintegral_congr fun u => ?_
      rw [ENNReal.ofReal_rpow_of_nonneg (hFnn u) hr0.le]
    rw [h1, ENNReal.ofReal_rpow_of_nonneg
      (integral_nonneg fun u => Real.rpow_nonneg (hFnn u) r) (by positivity)]
  have hR2 : (∫⁻ u, ENNReal.ofReal (G u) ^ s ∂(sphereMeasure n)) ^ (1 / s) =
      ENNReal.ofReal ((∫ u, (G u) ^ s ∂(sphereMeasure n)) ^ (1 / s)) := by
    have h1 : ∫⁻ u, ENNReal.ofReal (G u) ^ s ∂(sphereMeasure n) =
        ENNReal.ofReal (∫ u, (G u) ^ s ∂(sphereMeasure n)) := by
      rw [ofReal_integral_eq_lintegral_ofReal hGs_int
        (Eventually.of_forall fun u => Real.rpow_nonneg (hGnn u) s)]
      refine lintegral_congr fun u => ?_
      rw [ENNReal.ofReal_rpow_of_nonneg (hGnn u) hs0.le]
    rw [h1, ENNReal.ofReal_rpow_of_nonneg
      (integral_nonneg fun u => Real.rpow_nonneg (hGnn u) s) (by positivity)]
  change (∫⁻ u, ENNReal.ofReal (F u) * ENNReal.ofReal (G u) ∂(sphereMeasure n)) ≤ _ at hL
  rw [hLHS, hR1, hR2, ← ENNReal.ofReal_mul
    (Real.rpow_nonneg (integral_nonneg fun u => Real.rpow_nonneg (hFnn u) r) _)] at hL
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg
    (Real.rpow_nonneg (integral_nonneg fun u => Real.rpow_nonneg (hFnn u) r) _)
    (Real.rpow_nonneg (integral_nonneg fun u => Real.rpow_nonneg (hGnn u) s) _))).mp hL

/-- `I_0(φ) = ∫_{𝕊ⁿ⁻¹} φ(u)⁻¹ dσ(u)`. -/
def invIntegral {n : ℕ} (φ : PosContSphere n) : ℝ :=
  ∫ u : Sphere n, (φ u)⁻¹ ∂(sphereMeasure n)

theorem invIntegral_pos {n : ℕ} (hn : 0 < n) (φ : PosContSphere n) : 0 < invIntegral φ :=
  integral_pos_of_pos_cont hn (φ.continuous.inv₀ φ.ne_zero) fun u => inv_pos.mpr (φ.pos u)

theorem invIntegral_one {n : ℕ} (hn : 0 < n) :
    invIntegral (PosContSphere.one n) = (n : ℝ) * vol (unitBall n) := by
  simp [invIntegral, sphereMeasure_real_univ hn]

/-- The probability measure `dθ = (φ⁻¹ / ∫ φ⁻¹ dσ) dσ` from Definition 3.4. -/
def thetaMeasure {n : ℕ} (φ : PosContSphere n) : Measure (Sphere n) :=
  (sphereMeasure n).withDensity fun u => ENNReal.ofReal ((φ u)⁻¹ / invIntegral φ)

theorem isProbabilityMeasure_thetaMeasure {n : ℕ} (hn : 0 < n) (φ : PosContSphere n) :
    IsProbabilityMeasure (thetaMeasure φ) := by
  constructor
  rw [thetaMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hIpos : 0 < invIntegral φ := invIntegral_pos hn φ
  have hcont : Continuous (fun u : Sphere n => (φ u)⁻¹ / invIntegral φ) :=
    (φ.continuous.inv₀ φ.ne_zero).div_const _
  have hnn : ∀ u : Sphere n, 0 ≤ (φ u)⁻¹ / invIntegral φ := fun u =>
    div_nonneg (inv_nonneg.mpr (φ.nonneg u)) hIpos.le
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_of_continuous_sphere hcont)
    (Eventually.of_forall hnn), integral_div, show (∫ u, (φ u)⁻¹ ∂(sphereMeasure n)) = invIntegral φ from rfl,
    div_self hIpos.ne', ENNReal.ofReal_one]

theorem integral_thetaMeasure {n : ℕ} (hn : 0 < n) (φ : PosContSphere n)
    {g : Sphere n → ℝ} (_hg : Continuous g) :
    ∫ u : Sphere n, g u ∂(thetaMeasure φ) =
      (∫ u : Sphere n, (φ u)⁻¹ * g u ∂(sphereMeasure n)) / invIntegral φ := by
  have hIpos : 0 < invIntegral φ := invIntegral_pos hn φ
  have hdens_cont : Continuous (fun u : Sphere n => (φ u)⁻¹ / invIntegral φ) :=
    (φ.continuous.inv₀ φ.ne_zero).div_const _
  have hdens_nn : ∀ u : Sphere n, 0 ≤ (φ u)⁻¹ / invIntegral φ := fun u =>
    div_nonneg (inv_nonneg.mpr (φ.nonneg u)) hIpos.le
  have hdens_meas : Measurable (fun u : Sphere n => ENNReal.ofReal ((φ u)⁻¹ / invIntegral φ)) :=
    ENNReal.continuous_ofReal.measurable.comp hdens_cont.measurable
  rw [thetaMeasure, integral_withDensity_eq_integral_toReal_smul hdens_meas
    (Eventually.of_forall fun u => ENNReal.ofReal_lt_top)]
  have heq : (fun u : Sphere n => (ENNReal.ofReal ((φ u)⁻¹ / invIntegral φ)).toReal • g u) =
      fun u => (invIntegral φ)⁻¹ * ((φ u)⁻¹ * g u) := by
    funext u
    rw [smul_eq_mul, ENNReal.toReal_ofReal (hdens_nn u), div_eq_mul_inv]
    ring
  rw [heq, integral_const_mul, div_eq_inv_mul]

/-- Jensen's inequality for `exp` with respect to the probability measure `dθ`. -/
theorem exp_integral_theta_le {n : ℕ} (hn : 0 < n) (φ : PosContSphere n)
    {g : Sphere n → ℝ} (hg : Continuous g) :
    Real.exp (∫ u : Sphere n, g u ∂(thetaMeasure φ)) ≤
      ∫ u : Sphere n, Real.exp (g u) ∂(thetaMeasure φ) := by
  have : IsProbabilityMeasure (thetaMeasure φ) := isProbabilityMeasure_thetaMeasure hn φ
  have : CompactSpace (Sphere n) := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have hint1 : Integrable g (thetaMeasure φ) :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)
  have hint2 : Integrable (Real.exp ∘ g) (thetaMeasure φ) :=
    (Real.continuous_exp.comp hg).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (Eventually.of_forall fun _ => Set.mem_univ _) hint1 hint2

/-! ### Definition 3.4: Functionals `𝒜_p^φ`, `ℬ_p^φ`, `Ω_p^φ`, and `Ω` -/

/-- `I_p^φ(K) = ∫_{𝕊ⁿ⁻¹} h_K(u)^p / φ(u) dσ(u)`. -/
def lpSupportIntegral {n : ℕ} (p : ℝ) (φ : PosContSphere n) (K : ConvexBody (E n)) : ℝ :=
  ∫ u : Sphere n, (supportOnSphere K u) ^ p / φ u ∂(sphereMeasure n)

theorem lpSupportIntegral_pos {n : ℕ} (hn : 0 < n) (p : ℝ) (φ : PosContSphere n)
    {K : ConvexBody (E n)} (hK : HasOriginInInterior K) :
    0 < lpSupportIntegral p φ K := by
  refine integral_pos_of_pos_cont hn ?_ fun u =>
    div_pos (Real.rpow_pos_of_pos (supportOnSphere_pos_of_hasOriginInInterior hK u) p) (φ.pos u)
  exact ((continuous_supportOnSphere K).rpow_const fun u =>
    Or.inl (supportOnSphere_pos_of_hasOriginInInterior hK u).ne').div φ.continuous φ.ne_zero

theorem lpSupportIntegral_zero {n : ℕ} (φ : PosContSphere n) (K : ConvexBody (E n)) :
    lpSupportIntegral 0 φ K = invIntegral φ := by
  simp [lpSupportIntegral, invIntegral, one_div]

/-- Functional `𝒜_p^φ(K)` from Definition 3.4. -/
def functionalA {n : ℕ} (p : ℝ) (φ : PosContSphere n) (K : ConvexBody (E n)) : ℝ :=
  if p = 0 then
    vol K * Real.exp
      ((∫ u : Sphere n, -((φ u)⁻¹ * Real.log (supportOnSphere K u)) ∂(sphereMeasure n)) /
        ((1 / (n : ℝ)) * invIntegral φ))
  else
    vol K * (lpSupportIntegral p φ K) ^ (-(n : ℝ) / p)

/-- Functional `Ω_p^φ(K)` from Definition 3.4 (evaluated at a curvature function `f ∈ C⁺(𝕊ⁿ⁻¹)`). -/
def functionalOmega {n : ℕ} (p : ℝ) (φ : PosContSphere n) (f : PosContSphere n) : ℝ :=
  if p = 0 then
    Real.exp
      ((∫ u : Sphere n, (φ u)⁻¹ * Real.log (f u) ∂(sphereMeasure n)) /
        ((1 / (n : ℝ)) * invIntegral φ))
  else
    ∫ u : Sphere n, (φ u) ^ (1 / (p - 1)) * (f u) ^ (p / (p - 1)) ∂(sphereMeasure n)

/-- Functional `ℬ_p^φ(K)` from Definition 3.4 (evaluated at `K` and curvature function `f`). -/
def functionalB {n : ℕ} (p : ℝ) (φ : PosContSphere n)
    (K : ConvexBody (E n)) (f : PosContSphere n) : ℝ :=
  if p = 0 then
    (vol K) ^ (1 - (n : ℝ)) *
      (Real.exp (∫ u : Sphere n, Real.log (φ u * f u) ∂(thetaMeasure φ))) ^ n *
      (invIntegral φ) ^ n
  else
    (vol K) ^ (1 - (n : ℝ)) *
      (functionalOmega p φ f) ^ ((n : ℝ) * (p - 1) / p)

/-- Affine surface area `Ω(K) = Ω_{-n}^1(K) = ∫_{𝕊ⁿ⁻¹} f_K^{n/(n+1)} dσ` (Introduction & Def. 3.4). -/
def affineSurfaceArea {n : ℕ} (f : PosContSphere n) : ℝ :=
  functionalOmega (-(n : ℝ)) (PosContSphere.one n) f

theorem affineSurfaceArea_eq {n : ℕ} (hn : 0 < n) (f : PosContSphere n) :
    affineSurfaceArea f =
      ∫ u : Sphere n, (f u) ^ ((n : ℝ) / ((n : ℝ) + 1)) ∂(sphereMeasure n) := by
  have hn0 : -(n : ℝ) ≠ 0 := neg_ne_zero.mpr (Nat.cast_pos.mpr hn).ne'
  simp only [affineSurfaceArea, functionalOmega, hn0, ↓reduceIte]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  change (1 : ℝ) ^ (1 / (-(n : ℝ) - 1)) * (f u) ^ (-(n : ℝ) / (-(n : ℝ) - 1)) =
    (f u) ^ ((n : ℝ) / ((n : ℝ) + 1))
  rw [Real.one_rpow, one_mul]
  congr 1
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hden : (n : ℝ) + 1 ≠ 0 := by linarith
  have hden' : -(n : ℝ) - 1 ≠ 0 := by linarith
  field_simp [hden, hden']
  ring

theorem functionalA_pos {n : ℕ} (hn : 0 < n) (p : ℝ) (φ : PosContSphere n)
    {K : ConvexBody (E n)} (hK : HasOriginInInterior K) :
    0 < functionalA p φ K := by
  unfold functionalA
  split_ifs with hp
  · exact mul_pos (vol_pos_of_hasOriginInInterior hK) (Real.exp_pos _)
  · exact mul_pos (vol_pos_of_hasOriginInInterior hK)
      (Real.rpow_pos_of_pos (lpSupportIntegral_pos hn p φ hK) _)

theorem functionalOmega_pos {n : ℕ} (hn : 0 < n) (p : ℝ) (φ f : PosContSphere n) :
    0 < functionalOmega p φ f := by
  unfold functionalOmega
  split_ifs with hp
  · exact Real.exp_pos _
  · refine integral_pos_of_pos_cont hn ?_ fun u =>
      mul_pos (Real.rpow_pos_of_pos (φ.pos u) _) (Real.rpow_pos_of_pos (f.pos u) _)
    exact (φ.continuous.rpow_const fun u => Or.inl (φ.ne_zero u)).mul
      (f.continuous.rpow_const fun u => Or.inl (f.ne_zero u))

theorem functionalB_pos {n : ℕ} (hn : 0 < n) (p : ℝ) (φ : PosContSphere n)
    {K : ConvexBody (E n)} (hK : HasOriginInInterior K) (f : PosContSphere n) :
    0 < functionalB p φ K f := by
  unfold functionalB
  split_ifs with hp
  · exact mul_pos (mul_pos (Real.rpow_pos_of_pos (vol_pos_of_hasOriginInInterior hK) _)
      (pow_pos (Real.exp_pos _) n)) (pow_pos (invIntegral_pos hn φ) n)
  · exact mul_pos (Real.rpow_pos_of_pos (vol_pos_of_hasOriginInInterior hK) _)
      (Real.rpow_pos_of_pos (functionalOmega_pos hn p φ f) _)

/-- Rewrite `𝒜_0^φ(K)` in terms of the probability measure `dθ`. -/
theorem functionalA_zero_eq_theta {n : ℕ} (hn : 0 < n) (φ : PosContSphere n)
    {K : ConvexBody (E n)} (hK : HasOriginInInterior K) :
    functionalA 0 φ K =
      vol K * Real.exp (-(n : ℝ) * ∫ u : Sphere n, Real.log (supportOnSphere K u) ∂(thetaMeasure φ)) := by
  have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hI0 : invIntegral φ ≠ 0 := (invIntegral_pos hn φ).ne'
  have hlogc : Continuous (fun u : Sphere n => Real.log (supportOnSphere K u)) :=
    (continuous_supportOnSphere K).log fun u => (supportOnSphere_pos_of_hasOriginInInterior hK u).ne'
  simp only [functionalA, ↓reduceIte]
  rw [integral_thetaMeasure hn φ hlogc, integral_neg]
  congr 2
  field_simp [hn0, hI0]

/-- Rewrite `Ω_0^φ(f)` in terms of the probability measure `dθ`. -/
theorem functionalOmega_zero_eq_theta {n : ℕ} (hn : 0 < n) (φ f : PosContSphere n) :
    functionalOmega 0 φ f =
      Real.exp ((n : ℝ) * ∫ u : Sphere n, Real.log (f u) ∂(thetaMeasure φ)) := by
  have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hI0 : invIntegral φ ≠ 0 := (invIntegral_pos hn φ).ne'
  have hlogc : Continuous (fun u : Sphere n => Real.log (f u)) :=
    f.continuous.log f.ne_zero
  simp only [functionalOmega, ↓reduceIte]
  rw [integral_thetaMeasure hn φ hlogc]
  congr 1
  field_simp [hn0, hI0]

/-- Constant factor `γ_0(φ) = (∫ φ⁻¹ dσ)^n · exp(n ∫ log φ dθ) > 0` relating `ℬ_0^φ` and `Ω_0^φ`. -/
def zeroGamma {n : ℕ} (φ : PosContSphere n) : ℝ :=
  (invIntegral φ) ^ n * Real.exp ((n : ℝ) * ∫ u : Sphere n, Real.log (φ u) ∂(thetaMeasure φ))

theorem zeroGamma_pos {n : ℕ} (hn : 0 < n) (φ : PosContSphere n) : 0 < zeroGamma φ :=
  mul_pos (pow_pos (invIntegral_pos hn φ) n) (Real.exp_pos _)

/-- Exact factorization `ℬ_0^φ(K) = V(K)^{1-n} · γ_0(φ) · Ω_0^φ(K)`. -/
theorem functionalB_zero_eq_gamma_mul_omega {n : ℕ} (hn : 0 < n)
    (φ : PosContSphere n) (K : ConvexBody (E n)) (f : PosContSphere n) :
    functionalB 0 φ K f = (vol K) ^ (1 - (n : ℝ)) * zeroGamma φ * functionalOmega 0 φ f := by
  have : IsProbabilityMeasure (thetaMeasure φ) := isProbabilityMeasure_thetaMeasure hn φ
  have : CompactSpace (Sphere n) := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have hlogφ : Integrable (fun u => Real.log (φ u)) (thetaMeasure φ) :=
    (φ.continuous.log φ.ne_zero).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hlogf : Integrable (fun u => Real.log (f u)) (thetaMeasure φ) :=
    (f.continuous.log f.ne_zero).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsplit : ∫ u : Sphere n, Real.log (φ u * f u) ∂(thetaMeasure φ) =
      (∫ u : Sphere n, Real.log (φ u) ∂(thetaMeasure φ)) +
      (∫ u : Sphere n, Real.log (f u) ∂(thetaMeasure φ)) := by
    rw [← integral_add hlogφ hlogf]
    refine integral_congr_ae (Eventually.of_forall fun u => Real.log_mul (φ.ne_zero u) (f.ne_zero u))
  simp only [functionalB, ↓reduceIte, zeroGamma]
  rw [functionalOmega_zero_eq_theta hn φ f, hsplit, ← Real.exp_natCast_mul, mul_add, Real.exp_add]
  ring

/-- Special case `p = -n, φ ≡ 1`: `𝒜_{-n}^1(K) = n · V(K) · V(K°)`. -/
theorem functionalA_neg_n_one {n : ℕ} (hn : 0 < n) {K : ConvexBody (E n)}
    (hK : HasOriginInInterior K) :
    functionalA (-(n : ℝ)) (PosContSphere.one n) K = (n : ℝ) * vol K * vol (polarBody K hK) := by
  have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hne : -(n : ℝ) ≠ 0 := neg_ne_zero.mpr hn0
  simp only [functionalA, hne, ↓reduceIte, lpSupportIntegral, PosContSphere.one_apply, div_one]
  rw [div_self hne, Real.rpow_one, vol_polarBody hn hK]
  field_simp [hn0]

/-- Special case `p = -n, φ ≡ 1`: `ℬ_{-n}^1(K) = V(K)^{1-n} · Ω(K)^{n+1}`. -/
theorem functionalB_neg_n_one {n : ℕ} (hn : 0 < n) (K : ConvexBody (E n)) (f : PosContSphere n) :
    functionalB (-(n : ℝ)) (PosContSphere.one n) K f =
      (vol K) ^ (1 - (n : ℝ)) * (affineSurfaceArea f) ^ (n + 1) := by
  have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hne : -(n : ℝ) ≠ 0 := neg_ne_zero.mpr hn0
  simp only [functionalB, hne, ↓reduceIte, affineSurfaceArea]
  have hexp : (n : ℝ) * (-(n : ℝ) - 1) / -(n : ℝ) = ((n + 1 : ℕ) : ℝ) := by
    push_cast; field_simp [hn0]; ring
  rw [hexp, Real.rpow_natCast]

/-- Scale invariance of `𝒜_p^φ`: for `c > 0`, `𝒜_p^φ(c • K) = 𝒜_p^φ(K)`. -/
theorem functionalA_smul {n : ℕ} (hn : 0 < n) (p : ℝ) (φ : PosContSphere n)
    {c : ℝ} (hc : 0 < c) {K : ConvexBody (E n)} (hK : HasOriginInInterior K) :
    functionalA p φ (c • K) = functionalA p φ K := by
  by_cases hp : p = 0
  · subst hp
    rw [functionalA_zero_eq_theta hn φ (hasOriginInInterior_smul hc hK),
      functionalA_zero_eq_theta hn φ hK, vol_smul_of_nonneg hc.le]
    have : IsProbabilityMeasure (thetaMeasure φ) := isProbabilityMeasure_thetaMeasure hn φ
    have : CompactSpace (Sphere n) := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
    have hlogK : Integrable (fun u => Real.log (supportOnSphere K u)) (thetaMeasure φ) :=
      ((continuous_supportOnSphere K).log fun u =>
        (supportOnSphere_pos_of_hasOriginInInterior hK u).ne').integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hsplit : ∫ u : Sphere n, Real.log (supportOnSphere (c • K) u) ∂(thetaMeasure φ) =
        Real.log c + ∫ u : Sphere n, Real.log (supportOnSphere K u) ∂(thetaMeasure φ) := by
      have heq : (fun u : Sphere n => Real.log (supportOnSphere (c • K) u)) =
          fun u => Real.log c + Real.log (supportOnSphere K u) := by
        funext u
        rw [supportOnSphere_smul_body K hc.le u,
          Real.log_mul hc.ne' (supportOnSphere_pos_of_hasOriginInInterior hK u).ne']
      rw [heq, integral_add (integrable_const _) hlogK, integral_const,
        probReal_univ, one_smul]
    rw [hsplit, mul_add, Real.exp_add]
    have hexpc : c ^ n * Real.exp (-(n : ℝ) * Real.log c) = 1 := by
      rw [← Real.rpow_natCast c n, Real.rpow_def_of_pos hc, mul_comm (Real.log c) (n : ℝ),
        ← Real.exp_add]
      simp
    calc c ^ n * vol K * (Real.exp (-(n : ℝ) * Real.log c) *
            Real.exp (-(n : ℝ) * ∫ u, Real.log (supportOnSphere K u) ∂(thetaMeasure φ)))
        = (c ^ n * Real.exp (-(n : ℝ) * Real.log c)) *
            (vol K * Real.exp (-(n : ℝ) * ∫ u, Real.log (supportOnSphere K u) ∂(thetaMeasure φ))) := by ring
      _ = vol K * Real.exp (-(n : ℝ) * ∫ u, Real.log (supportOnSphere K u) ∂(thetaMeasure φ)) := by
          rw [hexpc, one_mul]
  · simp only [functionalA, hp, ↓reduceIte]
    rw [vol_smul_of_nonneg hc.le]
    have hIp : lpSupportIntegral p φ (c • K) = c ^ p * lpSupportIntegral p φ K := by
      unfold lpSupportIntegral
      have heq : (fun u : Sphere n => (supportOnSphere (c • K) u) ^ p / φ u) =
          fun u => c ^ p * ((supportOnSphere K u) ^ p / φ u) := by
        funext u
        rw [supportOnSphere_smul_body K hc.le u,
          Real.mul_rpow hc.le (supportOnSphere_pos_of_hasOriginInInterior hK u).le, mul_div_assoc]
      rw [heq, integral_const_mul]
    rw [hIp, Real.mul_rpow (Real.rpow_nonneg hc.le p) (lpSupportIntegral_pos hn p φ hK).le,
      ← Real.rpow_mul hc.le, show p * (-(n : ℝ) / p) = -(n : ℝ) by field_simp [hp]]
    have hcancel : c ^ n * c ^ (-(n : ℝ)) = 1 := by
      rw [← Real.rpow_natCast c n, ← Real.rpow_add hc, add_neg_cancel, Real.rpow_zero]
    calc c ^ n * vol K * (c ^ (-(n : ℝ)) * lpSupportIntegral p φ K ^ (-(n : ℝ) / p))
        = (c ^ n * c ^ (-(n : ℝ))) * (vol K * lpSupportIntegral p φ K ^ (-(n : ℝ) / p)) := by ring
      _ = vol K * lpSupportIntegral p φ K ^ (-(n : ℝ) / p) := by rw [hcancel, one_mul]

/-! ### Equation (3.4): Key identity for curvature image curvature function (3.1) -/

/-- The curvature function formula (3.1) of `Λ_p^φ K`:
`f(u) = (V(K) / ((1/n) ∫ h_K^p / φ dσ)) · (h_K(u)^{p-1} / φ(u))`. -/
def curvatureImageFn {n : ℕ} (hn : 0 < n) (p : ℝ) (φ : PosContSphere n)
    (K : ConvexBody (E n)) (hK : HasOriginInInterior K) : PosContSphere n where
  toFun u :=
    (vol K / ((1 / (n : ℝ)) * lpSupportIntegral p φ K)) *
      ((supportOnSphere K u) ^ (p - 1) / φ u)
  continuous' := by
    refine continuous_const.mul ?_
    exact ((continuous_supportOnSphere K).rpow_const fun u =>
      Or.inl (supportOnSphere_pos_of_hasOriginInInterior hK u).ne').div φ.continuous φ.ne_zero
  pos' u := by
    have hV : 0 < vol K := vol_pos_of_hasOriginInInterior hK
    have hI : 0 < lpSupportIntegral p φ K := lpSupportIntegral_pos hn p φ hK
    have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    exact mul_pos (div_pos hV (mul_pos (div_pos one_pos hn') hI))
      (div_pos (Real.rpow_pos_of_pos (supportOnSphere_pos_of_hasOriginInInterior hK u) _) (φ.pos u))

/-- **Equation (3.4)** (`\eqref{key identity}`): for any `n > 0`, `p ≠ 1`, `K, K_img ∈ 𝒦_o`,
if `f_img` is the curvature image function (3.1) of `K`, then
`ℬ_p^φ(K_img) = n^n · (V(K) / V(K_img))^{n-1} · 𝒜_p^φ(K)`. -/
theorem key_identity {n : ℕ} (hn : 0 < n) {p : ℝ} (hp1 : p ≠ 1) (φ : PosContSphere n)
    {K K_img : ConvexBody (E n)} (hK : HasOriginInInterior K) (hKimg : HasOriginInInterior K_img) :
    functionalB p φ K_img (curvatureImageFn hn p φ K hK) =
      (n : ℝ) ^ n * (vol K / vol K_img) ^ (n - 1) * functionalA p φ K := by
  have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hVK : 0 < vol K := vol_pos_of_hasOriginInInterior hK
  have hVimg : 0 < vol K_img := vol_pos_of_hasOriginInInterior hKimg
  have hI : 0 < lpSupportIntegral p φ K := lpSupportIntegral_pos hn p φ hK
  -- Simplify `(vol K_img)^{1 - n}` vs `(vol K / vol K_img)^{n - 1}`.
  have hpow_vol : (vol K_img) ^ (1 - (n : ℝ)) * (vol K) ^ n =
      (vol K / vol K_img) ^ (n - 1) * vol K := by
    have h1 : (vol K_img) ^ (1 - (n : ℝ)) = ((vol K_img) ^ (n - 1))⁻¹ := by
      rw [← Real.rpow_natCast (vol K_img) (n - 1), ← Real.rpow_neg hVimg.le,
        Nat.cast_sub hn]
      push_cast; ring_nf
    have h2 : (vol K) ^ n = (vol K) ^ (n - 1) * vol K := by
      cases n with
      | zero => omega
      | succ k => simp [pow_succ]
    rw [h1, h2, div_pow]
    field_simp [(pow_pos hVimg (n - 1)).ne']
  by_cases hp0 : p = 0
  · subst hp0
    have hI0 : 0 < invIntegral φ := invIntegral_pos hn φ
    have : IsProbabilityMeasure (thetaMeasure φ) := isProbabilityMeasure_thetaMeasure hn φ
    have : CompactSpace (Sphere n) := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
    let C : ℝ := (n : ℝ) * vol K / invIntegral φ
    have hCpos : 0 < C := div_pos (mul_pos (Nat.cast_pos.mpr hn) hVK) hI0
    have hprod_eq : ∀ u : Sphere n,
        φ u * curvatureImageFn hn 0 φ K hK u = C * (supportOnSphere K u)⁻¹ := by
      intro u
      have hu : 0 < supportOnSphere K u := supportOnSphere_pos_of_hasOriginInInterior hK u
      simp only [curvatureImageFn, PosContSphere.coe_mk, lpSupportIntegral_zero,
        zero_sub, Real.rpow_neg_one, C]
      field_simp [hn0, hI0.ne', φ.ne_zero u, hu.ne']
    have hlogK : Integrable (fun u => Real.log (supportOnSphere K u)) (thetaMeasure φ) :=
      ((continuous_supportOnSphere K).log fun u =>
        (supportOnSphere_pos_of_hasOriginInInterior hK u).ne').integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint_eq : ∫ u : Sphere n, Real.log (φ u * curvatureImageFn hn 0 φ K hK u) ∂(thetaMeasure φ) =
        Real.log C - ∫ u : Sphere n, Real.log (supportOnSphere K u) ∂(thetaMeasure φ) := by
      have heq : (fun u : Sphere n => Real.log (φ u * curvatureImageFn hn 0 φ K hK u)) =
          fun u => Real.log C - Real.log (supportOnSphere K u) := by
        funext u
        rw [hprod_eq u,
          Real.log_mul hCpos.ne' (inv_ne_zero (supportOnSphere_pos_of_hasOriginInInterior hK u).ne'),
          Real.log_inv, sub_eq_add_neg]
      rw [heq, integral_sub (integrable_const _) hlogK, integral_const, probReal_univ, one_smul]
    simp only [functionalB, ↓reduceIte]
    rw [functionalA_zero_eq_theta hn φ hK, hint_eq, Real.exp_sub, Real.exp_log hCpos,
      div_pow, ← Real.exp_natCast_mul]
    have hCpow : C ^ n * (invIntegral φ) ^ n = (n : ℝ) ^ n * (vol K) ^ n := by
      simp only [C, div_pow, mul_pow]
      field_simp [(pow_pos hI0 n).ne']
    have hneg_mul : -((n : ℝ) * ∫ u : Sphere n, Real.log (supportOnSphere K u) ∂(thetaMeasure φ)) =
        -(n : ℝ) * ∫ u : Sphere n, Real.log (supportOnSphere K u) ∂(thetaMeasure φ) := by ring
    rw [div_eq_mul_inv, ← Real.exp_neg, hneg_mul]
    calc (vol K_img) ^ (1 - (n : ℝ)) *
            (C ^ n * Real.exp (-(n : ℝ) * ∫ u, Real.log (supportOnSphere K u) ∂(thetaMeasure φ))) *
            (invIntegral φ) ^ n
        = (vol K_img) ^ (1 - (n : ℝ)) * (C ^ n * (invIntegral φ) ^ n) *
            Real.exp (-(n : ℝ) * ∫ u, Real.log (supportOnSphere K u) ∂(thetaMeasure φ)) := by ring
      _ = (n : ℝ) ^ n * ((vol K_img) ^ (1 - (n : ℝ)) * (vol K) ^ n) *
            Real.exp (-(n : ℝ) * ∫ u, Real.log (supportOnSphere K u) ∂(thetaMeasure φ)) := by
          rw [hCpow]; ring
      _ = (n : ℝ) ^ n * (vol K / vol K_img) ^ (n - 1) *
            (vol K * Real.exp (-(n : ℝ) * ∫ u, Real.log (supportOnSphere K u) ∂(thetaMeasure φ))) := by
          rw [hpow_vol]; ring
  · -- Case p ≠ 0, p ≠ 1.
    have hp1' : p - 1 ≠ 0 := sub_ne_zero.mpr hp1
    let C : ℝ := (n : ℝ) * vol K / lpSupportIntegral p φ K
    have hCpos : 0 < C := div_pos (mul_pos (Nat.cast_pos.mpr hn) hVK) hI
    have hf_eq : ∀ u : Sphere n, curvatureImageFn hn p φ K hK u =
        C * ((supportOnSphere K u) ^ (p - 1) / φ u) := by
      intro u
      simp only [curvatureImageFn, C]
      field_simp [hn0, hI.ne', φ.ne_zero u]
    have hOmega_eq : functionalOmega p φ (curvatureImageFn hn p φ K hK) =
        C ^ (p / (p - 1)) * lpSupportIntegral p φ K := by
      simp only [functionalOmega, hp0, ↓reduceIte]
      have heq : (fun u : Sphere n => (φ u) ^ (1 / (p - 1)) * (curvatureImageFn hn p φ K hK u) ^ (p / (p - 1))) =
          fun u => C ^ (p / (p - 1)) * ((supportOnSphere K u) ^ p / φ u) := by
        funext u
        have hu : 0 < supportOnSphere K u := supportOnSphere_pos_of_hasOriginInInterior hK u
        rw [hf_eq u, Real.mul_rpow hCpos.le (div_nonneg (Real.rpow_nonneg hu.le _) (φ.nonneg u)),
          Real.div_rpow (Real.rpow_nonneg hu.le _) (φ.nonneg u),
          ← Real.rpow_mul hu.le, show (p - 1) * (p / (p - 1)) = p by field_simp [hp1']]
        have hφ_comb : (φ u) ^ (1 / (p - 1)) / (φ u) ^ (p / (p - 1)) = (φ u)⁻¹ := by
          rw [← Real.rpow_sub (φ.pos u),
            show 1 / (p - 1) - p / (p - 1) = -1 by field_simp [hp1']; ring,
            Real.rpow_neg_one]
        calc (φ u) ^ (1 / (p - 1)) * (C ^ (p / (p - 1)) * ((supportOnSphere K u) ^ p / (φ u) ^ (p / (p - 1))))
            = C ^ (p / (p - 1)) * ((supportOnSphere K u) ^ p *
                ((φ u) ^ (1 / (p - 1)) / (φ u) ^ (p / (p - 1)))) := by ring
          _ = C ^ (p / (p - 1)) * ((supportOnSphere K u) ^ p / φ u) := by
              rw [hφ_comb, ← div_eq_mul_inv]
      rw [heq, integral_const_mul]
      rfl
    have hOmega_pow : (functionalOmega p φ (curvatureImageFn hn p φ K hK)) ^ ((n : ℝ) * (p - 1) / p) =
        (n : ℝ) ^ n * (vol K) ^ n * (lpSupportIntegral p φ K) ^ (-(n : ℝ) / p) := by
      rw [hOmega_eq,
        Real.mul_rpow (Real.rpow_nonneg hCpos.le _) hI.le,
        ← Real.rpow_mul hCpos.le,
        show p / (p - 1) * ((n : ℝ) * (p - 1) / p) = (n : ℝ) by field_simp [hp0, hp1'],
        Real.rpow_natCast]
      simp only [C, div_pow, mul_pow]
      have hI_comb : ((lpSupportIntegral p φ K) ^ n)⁻¹ *
          (lpSupportIntegral p φ K) ^ ((n : ℝ) * (p - 1) / p) =
          (lpSupportIntegral p φ K) ^ (-(n : ℝ) / p) := by
        rw [← Real.rpow_natCast (lpSupportIntegral p φ K) n,
          ← Real.rpow_neg hI.le, ← Real.rpow_add hI]
        congr 1; field_simp [hp0]; ring
      calc (n : ℝ) ^ n * (vol K) ^ n / (lpSupportIntegral p φ K) ^ n *
              (lpSupportIntegral p φ K) ^ ((n : ℝ) * (p - 1) / p)
          = (n : ℝ) ^ n * (vol K) ^ n * (((lpSupportIntegral p φ K) ^ n)⁻¹ *
              (lpSupportIntegral p φ K) ^ ((n : ℝ) * (p - 1) / p)) := by ring
        _ = (n : ℝ) ^ n * (vol K) ^ n * (lpSupportIntegral p φ K) ^ (-(n : ℝ) / p) := by
            rw [hI_comb]
    simp only [functionalB, functionalA, hp0, ↓reduceIte]
    rw [hOmega_pow]
    calc (vol K_img) ^ (1 - (n : ℝ)) *
            ((n : ℝ) ^ n * (vol K) ^ n * (lpSupportIntegral p φ K) ^ (-(n : ℝ) / p))
        = (n : ℝ) ^ n * ((vol K_img) ^ (1 - (n : ℝ)) * (vol K) ^ n) *
            (lpSupportIntegral p φ K) ^ (-(n : ℝ) / p) := by ring
      _ = (n : ℝ) ^ n * (vol K / vol K_img) ^ (n - 1) *
            (vol K * (lpSupportIntegral p φ K) ^ (-(n : ℝ) / p)) := by
          rw [hpow_vol]; ring

/-- Introduction identity (p = -n, φ ≡ 1): `Ω(Λ K)^{n+1} = n^{n+1} V(K)^n V(K°)`. -/
theorem affineSurfaceArea_image_pow {n : ℕ} (hn : 0 < n)
    {K K_img : ConvexBody (E n)} (hK : HasOriginInInterior K) (hKimg : HasOriginInInterior K_img) :
    (affineSurfaceArea (curvatureImageFn hn (-(n : ℝ)) (PosContSphere.one n) K hK)) ^ (n + 1) =
      (n : ℝ) ^ (n + 1) * (vol K) ^ n * vol (polarBody K hK) := by
  have hp1 : -(n : ℝ) ≠ 1 := by
    have : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    linarith
  have hkid := key_identity hn hp1 (PosContSphere.one n) hK hKimg
  rw [functionalB_neg_n_one hn K_img _, functionalA_neg_n_one hn hK] at hkid
  have hVimg : 0 < vol K_img := vol_pos_of_hasOriginInInterior hKimg
  have hVpos_pow : 0 < (vol K_img) ^ (1 - (n : ℝ)) := Real.rpow_pos_of_pos hVimg _
  have hcancel : (vol K_img) ^ (1 - (n : ℝ)) * (vol K_img) ^ (n - 1) = 1 := by
    rw [← Real.rpow_natCast (vol K_img) (n - 1), ← Real.rpow_add hVimg, Nat.cast_sub hn]
    push_cast; ring_nf; exact Real.rpow_zero _
  have hmul := congrArg (fun t => t * (vol K_img) ^ (n - 1)) hkid
  have hL : (vol K_img) ^ (1 - (n : ℝ)) *
      (affineSurfaceArea (curvatureImageFn hn (-(n : ℝ)) (PosContSphere.one n) K hK)) ^ (n + 1) *
      (vol K_img) ^ (n - 1) =
      (affineSurfaceArea (curvatureImageFn hn (-(n : ℝ)) (PosContSphere.one n) K hK)) ^ (n + 1) := by
    calc _ = ((vol K_img) ^ (1 - (n : ℝ)) * (vol K_img) ^ (n - 1)) *
              (affineSurfaceArea (curvatureImageFn hn (-(n : ℝ)) (PosContSphere.one n) K hK)) ^ (n + 1) := by ring
      _ = _ := by rw [hcancel, one_mul]
  rw [hL] at hmul
  rw [hmul, div_pow]
  have hKn : (vol K) ^ (n - 1) * vol K = (vol K) ^ n := by
    cases n with
    | zero => omega
    | succ k => simp [pow_succ]
  have hnn : (n : ℝ) ^ n * (n : ℝ) = (n : ℝ) ^ (n + 1) := by rw [pow_succ]
  have hVimg_pow_ne : (vol K_img) ^ (n - 1) ≠ 0 := (pow_pos hVimg (n - 1)).ne'
  calc (n : ℝ) ^ n * ((vol K) ^ (n - 1) / (vol K_img) ^ (n - 1)) *
          ((n : ℝ) * vol K * vol (polarBody K hK)) * (vol K_img) ^ (n - 1)
      = ((n : ℝ) ^ n * (n : ℝ)) * ((vol K) ^ (n - 1) * vol K) * vol (polarBody K hK) *
          ((vol K_img) ^ (n - 1) / (vol K_img) ^ (n - 1)) := by ring
    _ = (n : ℝ) ^ (n + 1) * (vol K) ^ n * vol (polarBody K hK) := by
        rw [hnn, hKn, div_self hVimg_pow_ne, mul_one]

/-! ### Equation (3.5): Hölder and Jensen inequalities -/

/-- **Equation (3.5) for `p < 1`** (`\eqref{holder}`): for `L ∈ 𝒦`, `x ∈ int L`, and
positive continuous `f_L` satisfying `∫ h_{L-x} f_L dσ = n V(L)`,
`ℬ_p^φ(L) ≤ n^n 𝒜_p^φ(L - x)` for all `p < 1` (`p < 0`, `p = 0`, and `0 < p < 1`). -/
theorem holder_jensen_le {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : p < 1) (φ : PosContSphere n)
    {L : ConvexBody (E n)} {x : E n} (hx : x ∈ interior (L : Set (E n)))
    (f : PosContSphere n)
    (hV1 : ∫ u : Sphere n, supportOnSphere (translate L (-x)) u * f u ∂(sphereMeasure n) =
      (n : ℝ) * vol L) :
    functionalB p φ L f ≤ (n : ℝ) ^ n * functionalA p φ (translate L (-x)) := by
  have hLx : HasOriginInInterior (translate L (-x)) := hasOriginInInterior_translate_neg hx
  have hVL_eq : vol (translate L (-x)) = vol L := vol_translate L (-x)
  have hVL : 0 < vol L := by rw [← hVL_eq]; exact vol_pos_of_hasOriginInInterior hLx
  have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hpow_vol : (vol L) ^ (1 - (n : ℝ)) * (vol L) ^ n = vol L := by
    rw [← Real.rpow_natCast (vol L) n, ← Real.rpow_add hVL]
    ring_nf; exact Real.rpow_one (vol L)
  rcases lt_trichotomy p 0 with hpneg | rfl | hppos
  · -- Subcase 1: p < 0.
    have hp0 : p ≠ 0 := hpneg.ne
    have h1mp : 0 < 1 - p := by linarith
    have hmp : 0 < -p := neg_pos.mpr hpneg
    let r : ℝ := (1 - p) / (-p)
    let s : ℝ := 1 - p
    have hrs : r.HolderConjugate s := by
      rw [Real.holderConjugate_iff]
      refine ⟨by rw [one_lt_div hmp]; linarith, ?_⟩
      simp only [r, s]
      field_simp [h1mp.ne', hmp.ne']
      ring
    let h := supportOnSphere (translate L (-x))
    have hh_c : Continuous h := continuous_supportOnSphere (translate L (-x))
    have hh_pos : ∀ u, 0 < h u := supportOnSphere_pos_of_hasOriginInInterior hLx
    let F : Sphere n → ℝ := fun u => (h u * f u) ^ ((-p) / (1 - p))
    let G : Sphere n → ℝ := fun u => ((h u) ^ p / φ u) ^ (1 / (1 - p))
    have hFc : Continuous F := (hh_c.mul f.continuous).rpow_const fun _ => Or.inr (by positivity)
    have hGc : Continuous G :=
      ((hh_c.rpow_const fun u => Or.inl (hh_pos u).ne').div φ.continuous φ.ne_zero).rpow_const
        fun _ => Or.inr (by positivity)
    have hH := integral_mul_le_rpow_mul_rpow hrs hFc
      (fun u => Real.rpow_nonneg (mul_nonneg (hh_pos u).le (f.nonneg u)) _)
      hGc (fun u => Real.rpow_nonneg (div_nonneg (Real.rpow_nonneg (hh_pos u).le p) (φ.nonneg u)) _)
    have hFG_eq : ∀ u : Sphere n,
        F u * G u = (φ u) ^ (1 / (p - 1)) * (f u) ^ (p / (p - 1)) := by
      intro u
      have h1 : F u = (h u) ^ ((-p) / (1 - p)) * (f u) ^ ((-p) / (1 - p)) :=
        Real.mul_rpow (hh_pos u).le (f.nonneg u)
      have h2 : G u = (h u) ^ (p / (1 - p)) * (φ u) ^ (-(1 / (1 - p))) := by
        simp only [G]
        rw [Real.div_rpow (Real.rpow_nonneg (hh_pos u).le p) (φ.nonneg u),
          ← Real.rpow_mul (hh_pos u).le, div_eq_mul_inv, ← Real.rpow_neg (φ.nonneg u)]
        congr 2; ring
      rw [h1, h2]
      have hh_cancel : (h u) ^ ((-p) / (1 - p)) * (h u) ^ (p / (1 - p)) = 1 := by
        rw [← Real.rpow_add (hh_pos u),
          show (-p) / (1 - p) + p / (1 - p) = 0 by field_simp [h1mp.ne']; ring,
          Real.rpow_zero]
      have he1 : -(1 / (1 - p)) = 1 / (p - 1) := by field_simp [h1mp.ne', (sub_ne_zero.mpr hp.ne)]; ring
      have he2 : (-p) / (1 - p) = p / (p - 1) := by field_simp [h1mp.ne', (sub_ne_zero.mpr hp.ne)]; ring
      calc (h u) ^ ((-p) / (1 - p)) * (f u) ^ ((-p) / (1 - p)) *
              ((h u) ^ (p / (1 - p)) * (φ u) ^ (-(1 / (1 - p))))
          = ((h u) ^ ((-p) / (1 - p)) * (h u) ^ (p / (1 - p))) *
              ((φ u) ^ (-(1 / (1 - p))) * (f u) ^ ((-p) / (1 - p))) := by ring
        _ = (φ u) ^ (1 / (p - 1)) * (f u) ^ (p / (p - 1)) := by rw [hh_cancel, one_mul, he1, he2]
    have hFr_eq : ∀ u : Sphere n, (F u) ^ r = h u * f u := by
      intro u
      simp only [F]
      rw [← Real.rpow_mul (mul_nonneg (hh_pos u).le (f.nonneg u)),
        show (-p) / (1 - p) * r = 1 by simp only [r]; field_simp [h1mp.ne', hmp.ne'],
        Real.rpow_one]
    have hGs_eq : ∀ u : Sphere n, (G u) ^ s = (h u) ^ p / φ u := by
      intro u
      simp only [G]
      rw [← Real.rpow_mul (div_nonneg (Real.rpow_nonneg (hh_pos u).le p) (φ.nonneg u)),
        show 1 / (1 - p) * s = 1 by simp only [s]; field_simp [h1mp.ne'],
        Real.rpow_one]
    simp_rw [hFG_eq, hFr_eq, hGs_eq] at hH
    rw [hV1] at hH
    have hOmega_le : functionalOmega p φ f ≤
        ((n : ℝ) * vol L) ^ (1 / r) * (lpSupportIntegral p φ (translate L (-x))) ^ (1 / s) := by
      simpa only [functionalOmega, hp0, ↓reduceIte, lpSupportIntegral] using hH
    -- Raise both sides to the positive power `n(p-1)/p = n(1-p)/(-p) > 0`.
    have hexp_pos : 0 < (n : ℝ) * (p - 1) / p := by
      have : (n : ℝ) * (p - 1) / p = (n : ℝ) * (1 - p) / (-p) := by field_simp [hp0, hmp.ne']; ring
      rw [this]; positivity
    have hpow := Real.rpow_le_rpow (functionalOmega_pos hn p φ f).le hOmega_le hexp_pos.le
    rw [Real.mul_rpow (Real.rpow_nonneg (mul_pos hn0 hVL).le _)
        (Real.rpow_nonneg (lpSupportIntegral_pos hn p φ hLx).le _),
      ← Real.rpow_mul (mul_pos hn0 hVL).le,
      ← Real.rpow_mul (lpSupportIntegral_pos hn p φ hLx).le,
      show 1 / r * ((n : ℝ) * (p - 1) / p) = (n : ℝ) by
        simp only [r]; field_simp [hp0, h1mp.ne', hmp.ne']; ring,
      show 1 / s * ((n : ℝ) * (p - 1) / p) = -(n : ℝ) / p by
        simp only [s]; field_simp [hp0, h1mp.ne']; ring,
      Real.rpow_natCast, mul_pow] at hpow
    simp only [functionalB, functionalA, hp0, ↓reduceIte]
    rw [hVL_eq]
    calc (vol L) ^ (1 - (n : ℝ)) * (functionalOmega p φ f) ^ ((n : ℝ) * (p - 1) / p)
        ≤ (vol L) ^ (1 - (n : ℝ)) *
            ((n : ℝ) ^ n * (vol L) ^ n * (lpSupportIntegral p φ (translate L (-x))) ^ (-(n : ℝ) / p)) :=
          mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hVL.le _)
      _ = (n : ℝ) ^ n * (((vol L) ^ (1 - (n : ℝ)) * (vol L) ^ n) *
            (lpSupportIntegral p φ (translate L (-x))) ^ (-(n : ℝ) / p)) := by ring
      _ = (n : ℝ) ^ n * (vol L * (lpSupportIntegral p φ (translate L (-x))) ^ (-(n : ℝ) / p)) := by
          rw [hpow_vol]
  · -- Subcase 2: p = 0 (Jensen's inequality for exp on dθ).
    have hI0 : 0 < invIntegral φ := invIntegral_pos hn φ
    have : IsProbabilityMeasure (thetaMeasure φ) := isProbabilityMeasure_thetaMeasure hn φ
    have : CompactSpace (Sphere n) := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
    let h := supportOnSphere (translate L (-x))
    have hh_c : Continuous h := continuous_supportOnSphere (translate L (-x))
    have hh_pos : ∀ u, 0 < h u := supportOnSphere_pos_of_hasOriginInInterior hLx
    let g : Sphere n → ℝ := fun u => Real.log (φ u * f u * h u)
    have hg_c : Continuous g :=
      ((φ.continuous.mul f.continuous).mul hh_c).log fun u =>
        mul_ne_zero (mul_ne_zero (φ.ne_zero u) (f.ne_zero u)) (hh_pos u).ne'
    have hJ := exp_integral_theta_le hn φ hg_c
    have hRHS : ∫ u : Sphere n, Real.exp (g u) ∂(thetaMeasure φ) = (n : ℝ) * vol L / invIntegral φ := by
      have hexp_eq : (fun u : Sphere n => Real.exp (g u)) = fun u => φ u * f u * h u := by
        funext u; exact Real.exp_log (mul_pos (mul_pos (φ.pos u) (f.pos u)) (hh_pos u))
      have hcont_prod : Continuous (fun u : Sphere n => φ u * f u * h u) :=
        (φ.continuous.mul f.continuous).mul hh_c
      rw [hexp_eq, integral_thetaMeasure hn φ hcont_prod]
      have hsimp : (fun u : Sphere n => (φ u)⁻¹ * (φ u * f u * h u)) = fun u => h u * f u := by
        funext u; field_simp [φ.ne_zero u]
      rw [hsimp, hV1]
    rw [hRHS] at hJ
    -- Split `∫ log(φ f h) dθ = ∫ log(φ f) dθ + ∫ log h dθ`.
    have hlog1 : Integrable (fun u => Real.log (φ u * f u)) (thetaMeasure φ) :=
      ((φ.continuous.mul f.continuous).log fun u => mul_ne_zero (φ.ne_zero u) (f.ne_zero u)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hlog2 : Integrable (fun u => Real.log (h u)) (thetaMeasure φ) :=
      (hh_c.log fun u => (hh_pos u).ne').integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hsplit : ∫ u : Sphere n, g u ∂(thetaMeasure φ) =
        (∫ u : Sphere n, Real.log (φ u * f u) ∂(thetaMeasure φ)) +
        (∫ u : Sphere n, Real.log (h u) ∂(thetaMeasure φ)) := by
      rw [← integral_add hlog1 hlog2]
      refine integral_congr_ae (Eventually.of_forall fun u =>
        Real.log_mul (mul_ne_zero (φ.ne_zero u) (f.ne_zero u)) (hh_pos u).ne')
    rw [hsplit, Real.exp_add] at hJ
    have hpow := pow_le_pow_left₀ (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le hJ n
    rw [mul_pow, div_pow, mul_pow,
      ← Real.exp_natCast_mul n (∫ u, Real.log (h u) ∂(thetaMeasure φ))] at hpow
    have hJ2 : (Real.exp (∫ u, Real.log (φ u * f u) ∂(thetaMeasure φ))) ^ n * (invIntegral φ) ^ n ≤
        (n : ℝ) ^ n * (vol L) ^ n *
          Real.exp (-(n : ℝ) * ∫ u, Real.log (h u) ∂(thetaMeasure φ)) := by
      have hmul := mul_le_mul_of_nonneg_right hpow
        (mul_nonneg (pow_nonneg hI0.le n)
          (Real.exp_pos (-(n : ℝ) * ∫ u, Real.log (h u) ∂(thetaMeasure φ))).le)
      have he1 : Real.exp ((n : ℝ) * ∫ u, Real.log (h u) ∂(thetaMeasure φ)) *
          Real.exp (-(n : ℝ) * ∫ u, Real.log (h u) ∂(thetaMeasure φ)) = 1 := by
        rw [← Real.exp_add]; simp
      have hL_simp : (Real.exp (∫ u, Real.log (φ u * f u) ∂(thetaMeasure φ))) ^ n *
          Real.exp ((n : ℝ) * ∫ u, Real.log (h u) ∂(thetaMeasure φ)) *
          ((invIntegral φ) ^ n * Real.exp (-(n : ℝ) * ∫ u, Real.log (h u) ∂(thetaMeasure φ))) =
          (Real.exp (∫ u, Real.log (φ u * f u) ∂(thetaMeasure φ))) ^ n * (invIntegral φ) ^ n := by
        calc _ = (Real.exp (∫ u, Real.log (φ u * f u) ∂(thetaMeasure φ))) ^ n * (invIntegral φ) ^ n *
                  (Real.exp ((n : ℝ) * ∫ u, Real.log (h u) ∂(thetaMeasure φ)) *
                    Real.exp (-(n : ℝ) * ∫ u, Real.log (h u) ∂(thetaMeasure φ))) := by ring
          _ = _ := by rw [he1, mul_one]
      have hR_simp : (n : ℝ) ^ n * (vol L) ^ n / (invIntegral φ) ^ n *
          ((invIntegral φ) ^ n * Real.exp (-(n : ℝ) * ∫ u, Real.log (h u) ∂(thetaMeasure φ))) =
          (n : ℝ) ^ n * (vol L) ^ n *
            Real.exp (-(n : ℝ) * ∫ u, Real.log (h u) ∂(thetaMeasure φ)) := by
        field_simp [(pow_pos hI0 n).ne']
      linarith
    simp only [functionalB, ↓reduceIte]
    rw [functionalA_zero_eq_theta hn φ hLx, hVL_eq]
    calc (vol L) ^ (1 - (n : ℝ)) *
            (Real.exp (∫ u, Real.log (φ u * f u) ∂(thetaMeasure φ))) ^ n * (invIntegral φ) ^ n
        = (vol L) ^ (1 - (n : ℝ)) *
            ((Real.exp (∫ u, Real.log (φ u * f u) ∂(thetaMeasure φ))) ^ n * (invIntegral φ) ^ n) := by ring
      _ ≤ (vol L) ^ (1 - (n : ℝ)) *
            ((n : ℝ) ^ n * (vol L) ^ n *
              Real.exp (-(n : ℝ) * ∫ u, Real.log (h u) ∂(thetaMeasure φ))) :=
          mul_le_mul_of_nonneg_left hJ2 (Real.rpow_nonneg hVL.le _)
      _ = (n : ℝ) ^ n * (((vol L) ^ (1 - (n : ℝ)) * (vol L) ^ n) *
            Real.exp (-(n : ℝ) * ∫ u, Real.log (h u) ∂(thetaMeasure φ))) := by ring
      _ = (n : ℝ) ^ n * (vol L *
            Real.exp (-(n : ℝ) * ∫ u, Real.log (h u) ∂(thetaMeasure φ))) := by rw [hpow_vol]
  · -- Subcase 3: 0 < p < 1.
    have hp0 : p ≠ 0 := hppos.ne'
    have h1mp : 0 < 1 - p := by linarith
    let r : ℝ := 1 / p
    let s : ℝ := 1 / (1 - p)
    have hrs : r.HolderConjugate s := by
      rw [Real.holderConjugate_iff]
      refine ⟨by rw [one_lt_div hppos]; exact hp, ?_⟩
      simp only [r, s, one_div, inv_inv]; ring
    let h := supportOnSphere (translate L (-x))
    have hh_c : Continuous h := continuous_supportOnSphere (translate L (-x))
    have hh_pos : ∀ u, 0 < h u := supportOnSphere_pos_of_hasOriginInInterior hLx
    let F : Sphere n → ℝ := fun u => (h u * f u) ^ p
    let G : Sphere n → ℝ := fun u => ((φ u) ^ (1 / (p - 1)) * (f u) ^ (p / (p - 1))) ^ (1 - p)
    have hFc : Continuous F := (hh_c.mul f.continuous).rpow_const fun _ => Or.inr hppos.le
    have hGc : Continuous G :=
      ((φ.continuous.rpow_const fun u => Or.inl (φ.ne_zero u)).mul
        (f.continuous.rpow_const fun u => Or.inl (f.ne_zero u))).rpow_const
        fun _ => Or.inr h1mp.le
    have hH := integral_mul_le_rpow_mul_rpow hrs hFc
      (fun u => Real.rpow_nonneg (mul_nonneg (hh_pos u).le (f.nonneg u)) p)
      hGc (fun u => Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg (φ.nonneg u) _)
        (Real.rpow_nonneg (f.nonneg u) _)) _)
    have hFG_eq : ∀ u : Sphere n, F u * G u = (h u) ^ p / φ u := by
      intro u
      have h1 : F u = (h u) ^ p * (f u) ^ p := Real.mul_rpow (hh_pos u).le (f.nonneg u)
      have h2 : G u = (φ u)⁻¹ * (f u) ^ (-p) := by
        simp only [G]
        rw [Real.mul_rpow (Real.rpow_nonneg (φ.nonneg u) _) (Real.rpow_nonneg (f.nonneg u) _),
          ← Real.rpow_mul (φ.nonneg u), ← Real.rpow_mul (f.nonneg u),
          show 1 / (p - 1) * (1 - p) = -1 by field_simp [sub_ne_zero.mpr hp.ne]; ring,
          show p / (p - 1) * (1 - p) = -p by field_simp [sub_ne_zero.mpr hp.ne]; ring,
          Real.rpow_neg_one]
      rw [h1, h2]
      have hf_cancel : (f u) ^ p * (f u) ^ (-p) = 1 := by
        rw [← Real.rpow_add (f.pos u), add_neg_cancel, Real.rpow_zero]
      calc (h u) ^ p * (f u) ^ p * ((φ u)⁻¹ * (f u) ^ (-p))
          = ((h u) ^ p * (φ u)⁻¹) * ((f u) ^ p * (f u) ^ (-p)) := by ring
        _ = (h u) ^ p / φ u := by rw [hf_cancel, mul_one, div_eq_mul_inv]
    have hFr_eq : ∀ u : Sphere n, (F u) ^ r = h u * f u := by
      intro u
      simp only [F]
      rw [← Real.rpow_mul (mul_nonneg (hh_pos u).le (f.nonneg u)),
        show p * r = 1 by simp only [r]; field_simp [hp0], Real.rpow_one]
    have hGs_eq : ∀ u : Sphere n, (G u) ^ s = (φ u) ^ (1 / (p - 1)) * (f u) ^ (p / (p - 1)) := by
      intro u
      simp only [G]
      rw [← Real.rpow_mul (mul_nonneg (Real.rpow_nonneg (φ.nonneg u) _) (Real.rpow_nonneg (f.nonneg u) _)),
        show (1 - p) * s = 1 by simp only [s]; field_simp [h1mp.ne'], Real.rpow_one]
    simp_rw [hFG_eq, hFr_eq, hGs_eq] at hH
    rw [hV1] at hH
    have hIp_le : lpSupportIntegral p φ (translate L (-x)) ≤
        ((n : ℝ) * vol L) ^ p * (functionalOmega p φ f) ^ (1 - p) := by
      simpa only [lpSupportIntegral, functionalOmega, hp0, ↓reduceIte, r, s, one_div, inv_inv] using hH
    -- Raise both sides to the NEGATIVE power `-n / p < 0` (reverses inequality!).
    have hexp_neg : -(n : ℝ) / p ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hppos.le
    have hpow := Real.rpow_le_rpow_of_nonpos (lpSupportIntegral_pos hn p φ hLx) hIp_le hexp_neg
    rw [Real.mul_rpow (Real.rpow_nonneg (mul_pos hn0 hVL).le p)
        (Real.rpow_nonneg (functionalOmega_pos hn p φ f).le (1 - p)),
      ← Real.rpow_mul (mul_pos hn0 hVL).le,
      ← Real.rpow_mul (functionalOmega_pos hn p φ f).le,
      show p * (-(n : ℝ) / p) = -(n : ℝ) by field_simp [hp0],
      show (1 - p) * (-(n : ℝ) / p) = (n : ℝ) * (p - 1) / p by field_simp [hp0]; ring] at hpow
    -- Multiply by `(n : ℝ) ^ n * vol L > 0`!
    have hcancel_n : (n : ℝ) ^ n * (vol L) * ((n : ℝ) * vol L) ^ (-(n : ℝ)) = (vol L) ^ (1 - (n : ℝ)) := by
      rw [Real.mul_rpow hn0.le hVL.le, ← Real.rpow_natCast (n : ℝ) n]
      have hn_c : (n : ℝ) ^ (n : ℝ) * (n : ℝ) ^ (-(n : ℝ)) = 1 := by
        rw [← Real.rpow_add hn0, add_neg_cancel, Real.rpow_zero]
      have hV_c : vol L * (vol L) ^ (-(n : ℝ)) = (vol L) ^ (1 - (n : ℝ)) := by
        conv_lhs => arg 1; rw [← Real.rpow_one (vol L)]
        rw [← Real.rpow_add hVL, sub_eq_add_neg]
      calc (n : ℝ) ^ (n : ℝ) * vol L * ((n : ℝ) ^ (-(n : ℝ)) * (vol L) ^ (-(n : ℝ)))
          = ((n : ℝ) ^ (n : ℝ) * (n : ℝ) ^ (-(n : ℝ))) * (vol L * (vol L) ^ (-(n : ℝ))) := by ring
        _ = (vol L) ^ (1 - (n : ℝ)) := by rw [hn_c, one_mul, hV_c]
    simp only [functionalB, functionalA, hp0, ↓reduceIte]
    rw [hVL_eq]
    calc (vol L) ^ (1 - (n : ℝ)) * (functionalOmega p φ f) ^ ((n : ℝ) * (p - 1) / p)
        = (n : ℝ) ^ n * vol L *
            (((n : ℝ) * vol L) ^ (-(n : ℝ)) * (functionalOmega p φ f) ^ ((n : ℝ) * (p - 1) / p)) := by
          rw [← mul_assoc, hcancel_n]
      _ ≤ (n : ℝ) ^ n * vol L * (lpSupportIntegral p φ (translate L (-x))) ^ (-(n : ℝ) / p) :=
          mul_le_mul_of_nonneg_left hpow (mul_nonneg (pow_nonneg hn0.le n) hVL.le)
      _ = (n : ℝ) ^ n * (vol L * (lpSupportIntegral p φ (translate L (-x))) ^ (-(n : ℝ) / p)) := by ring

/-- **Equation (3.5) for `p > 1`** (`\eqref{holder}`): for `L ∈ 𝒦`, `x ∈ int L`, and
positive continuous `f_L` satisfying `∫ h_{L-x} f_L dσ = n V(L)`,
`ℬ_p^φ(L) ≥ n^n 𝒜_p^φ(L - x)`. -/
theorem holder_ge {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : 1 < p) (φ : PosContSphere n)
    {L : ConvexBody (E n)} {x : E n} (hx : x ∈ interior (L : Set (E n)))
    (f : PosContSphere n)
    (hV1 : ∫ u : Sphere n, supportOnSphere (translate L (-x)) u * f u ∂(sphereMeasure n) =
      (n : ℝ) * vol L) :
    (n : ℝ) ^ n * functionalA p φ (translate L (-x)) ≤ functionalB p φ L f := by
  have hLx : HasOriginInInterior (translate L (-x)) := hasOriginInInterior_translate_neg hx
  have hVL_eq : vol (translate L (-x)) = vol L := vol_translate L (-x)
  have hVL : 0 < vol L := by rw [← hVL_eq]; exact vol_pos_of_hasOriginInInterior hLx
  have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  let q : ℝ := p / (p - 1)
  have hpq : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp, ?_⟩
    simp only [q]; field_simp [hp0.ne', hp1.ne']; ring
  let h := supportOnSphere (translate L (-x))
  have hh_c : Continuous h := continuous_supportOnSphere (translate L (-x))
  have hh_pos : ∀ u, 0 < h u := supportOnSphere_pos_of_hasOriginInInterior hLx
  let F : Sphere n → ℝ := fun u => h u * (φ u) ^ (-(1 / p))
  let G : Sphere n → ℝ := fun u => (φ u) ^ (1 / p) * f u
  have hFc : Continuous F := hh_c.mul (φ.continuous.rpow_const fun u => Or.inl (φ.ne_zero u))
  have hGc : Continuous G := (φ.continuous.rpow_const fun u => Or.inl (φ.ne_zero u)).mul f.continuous
  have hH := integral_mul_le_rpow_mul_rpow hpq hFc
    (fun u => mul_nonneg (hh_pos u).le (Real.rpow_nonneg (φ.nonneg u) _))
    hGc (fun u => mul_nonneg (Real.rpow_nonneg (φ.nonneg u) _) (f.nonneg u))
  have hFG_eq : ∀ u : Sphere n, F u * G u = h u * f u := by
    intro u
    simp only [F, G]
    have hc : (φ u) ^ (-(1 / p)) * (φ u) ^ (1 / p) = 1 := by
      rw [← Real.rpow_add (φ.pos u), neg_add_cancel, Real.rpow_zero]
    calc h u * (φ u) ^ (-(1 / p)) * ((φ u) ^ (1 / p) * f u)
        = (h u * f u) * ((φ u) ^ (-(1 / p)) * (φ u) ^ (1 / p)) := by ring
      _ = h u * f u := by rw [hc, mul_one]
  have hFp_eq : ∀ u : Sphere n, (F u) ^ p = (h u) ^ p / φ u := by
    intro u
    simp only [F]
    rw [Real.mul_rpow (hh_pos u).le (Real.rpow_nonneg (φ.nonneg u) _),
      ← Real.rpow_mul (φ.nonneg u), show -(1 / p) * p = -1 by field_simp [hp0.ne'],
      Real.rpow_neg_one, div_eq_mul_inv]
  have hGq_eq : ∀ u : Sphere n, (G u) ^ q = (φ u) ^ (1 / (p - 1)) * (f u) ^ (p / (p - 1)) := by
    intro u
    simp only [G]
    rw [Real.mul_rpow (Real.rpow_nonneg (φ.nonneg u) _) (f.nonneg u),
      ← Real.rpow_mul (φ.nonneg u),
      show 1 / p * q = 1 / (p - 1) by simp only [q]; field_simp [hp0.ne', hp1.ne']]
  simp_rw [hFG_eq, hFp_eq, hGq_eq] at hH
  rw [hV1] at hH
  have hH' : (n : ℝ) * vol L ≤
      (lpSupportIntegral p φ (translate L (-x))) ^ (1 / p) *
        (functionalOmega p φ f) ^ (1 / q) := by
    simpa only [lpSupportIntegral, functionalOmega, hp0.ne', ↓reduceIte] using hH
  have hpow := pow_le_pow_left₀ (mul_pos hn0 hVL).le hH' n
  rw [mul_pow, mul_pow,
    ← Real.rpow_natCast (_ ^ (1 / p)) n, ← Real.rpow_mul (lpSupportIntegral_pos hn p φ hLx).le,
    ← Real.rpow_natCast (_ ^ (1 / q)) n, ← Real.rpow_mul (functionalOmega_pos hn p φ f).le,
    show 1 / p * (n : ℝ) = (n : ℝ) / p by ring,
    show 1 / q * (n : ℝ) = (n : ℝ) * (p - 1) / p by simp only [q]; field_simp [hp0.ne', hp1.ne']] at hpow
  simp only [functionalA, functionalB, hp0.ne', ↓reduceIte]
  rw [hVL_eq]
  have hIpos : 0 < lpSupportIntegral p φ (translate L (-x)) := lpSupportIntegral_pos hn p φ hLx
  have hV_c : (vol L) ^ (1 - (n : ℝ)) * (vol L) ^ n = vol L := by
    rw [← Real.rpow_natCast (vol L) n, ← Real.rpow_add hVL]; ring_nf; exact Real.rpow_one _
  have hI_c : (lpSupportIntegral p φ (translate L (-x))) ^ (-(n : ℝ) / p) *
      (lpSupportIntegral p φ (translate L (-x))) ^ ((n : ℝ) / p) = 1 := by
    rw [← Real.rpow_add hIpos, show -(n : ℝ) / p + (n : ℝ) / p = 0 by ring, Real.rpow_zero]
  have hL_eq : (vol L) ^ (1 - (n : ℝ)) * (lpSupportIntegral p φ (translate L (-x))) ^ (-(n : ℝ) / p) *
      ((n : ℝ) ^ n * (vol L) ^ n) =
      (n : ℝ) ^ n * (vol L * (lpSupportIntegral p φ (translate L (-x))) ^ (-(n : ℝ) / p)) := by
    calc _ = (n : ℝ) ^ n * (((vol L) ^ (1 - (n : ℝ)) * (vol L) ^ n) *
              (lpSupportIntegral p φ (translate L (-x))) ^ (-(n : ℝ) / p)) := by ring
      _ = _ := by rw [hV_c]
  have hR_eq : (vol L) ^ (1 - (n : ℝ)) * (lpSupportIntegral p φ (translate L (-x))) ^ (-(n : ℝ) / p) *
      ((lpSupportIntegral p φ (translate L (-x))) ^ ((n : ℝ) / p) *
        (functionalOmega p φ f) ^ ((n : ℝ) * (p - 1) / p)) =
      (vol L) ^ (1 - (n : ℝ)) * (functionalOmega p φ f) ^ ((n : ℝ) * (p - 1) / p) := by
    calc _ = (vol L) ^ (1 - (n : ℝ)) *
              ((lpSupportIntegral p φ (translate L (-x))) ^ (-(n : ℝ) / p) *
                (lpSupportIntegral p φ (translate L (-x))) ^ ((n : ℝ) / p)) *
              (functionalOmega p φ f) ^ ((n : ℝ) * (p - 1) / p) := by ring
      _ = _ := by rw [hI_c, mul_one]
  have hmul' := mul_le_mul_of_nonneg_left hpow
    (mul_nonneg (Real.rpow_nonneg hVL.le (1 - (n : ℝ))) (Real.rpow_nonneg hIpos.le (-(n : ℝ) / p)))
  linarith

/-- Introduction Hölder inequality (line 82): for `L ∈ 𝒦_o` and curvature function `f_L`
satisfying `∫ h_L f_L dσ = n V(L)`, `Ω(L)^{n+1} ≤ n^{n+1} V(L)^n V(L°)`. -/
theorem affineSurfaceArea_pow_le {n : ℕ} (hn : 0 < n)
    {L : ConvexBody (E n)} (hL : HasOriginInInterior L) (f : PosContSphere n)
    (hV1 : ∫ u : Sphere n, supportOnSphere L u * f u ∂(sphereMeasure n) = (n : ℝ) * vol L) :
    (affineSurfaceArea f) ^ (n + 1) ≤ (n : ℝ) ^ (n + 1) * (vol L) ^ n * vol (polarBody L hL) := by
  have hp : -(n : ℝ) < 1 := by
    have : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    linarith
  have hV1' : ∫ u : Sphere n, supportOnSphere (translate L (-0)) u * f u ∂(sphereMeasure n) =
      (n : ℝ) * vol L := by simpa using hV1
  have h := holder_jensen_le hn hp (PosContSphere.one n) (x := 0) hL f hV1'
  rw [neg_zero, translate_zero, functionalB_neg_n_one hn L f, functionalA_neg_n_one hn hL] at h
  have hVL : 0 < vol L := vol_pos_of_hasOriginInInterior hL
  have hmul := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hVL.le ((n : ℝ) - 1))
  have hcancel : (vol L) ^ ((n : ℝ) - 1) * (vol L) ^ (1 - (n : ℝ)) = 1 := by
    rw [← Real.rpow_add hVL]; ring_nf; exact Real.rpow_zero _
  have hKn : (vol L) ^ ((n : ℝ) - 1) * vol L = (vol L) ^ n := by
    conv_lhs => arg 2; rw [← Real.rpow_one (vol L)]
    rw [← Real.rpow_add hVL, show (n : ℝ) - 1 + 1 = (n : ℝ) by ring, Real.rpow_natCast]
  have hnn : (n : ℝ) ^ n * (n : ℝ) = (n : ℝ) ^ (n + 1) := by rw [pow_succ]
  calc (affineSurfaceArea f) ^ (n + 1)
      = ((vol L) ^ ((n : ℝ) - 1) * (vol L) ^ (1 - (n : ℝ))) * (affineSurfaceArea f) ^ (n + 1) := by
        rw [hcancel, one_mul]
    _ = (vol L) ^ ((n : ℝ) - 1) * ((vol L) ^ (1 - (n : ℝ)) * (affineSurfaceArea f) ^ (n + 1)) := by ring
    _ ≤ (vol L) ^ ((n : ℝ) - 1) * ((n : ℝ) ^ n * ((n : ℝ) * vol L * vol (polarBody L hL))) := hmul
    _ = ((n : ℝ) ^ n * (n : ℝ)) * ((vol L) ^ ((n : ℝ) - 1) * vol L) * vol (polarBody L hL) := by ring
    _ = (n : ℝ) ^ (n + 1) * (vol L) ^ n * vol (polarBody L hL) := by rw [hnn, hKn]

/-! ### Comparison and uniform upper-bound lemmas for Lemma 3.5 and Section 4 -/

/-- Uniform upper bound on `𝒜_p^φ(K)` from a uniform positive lower bound `a ≤ h_K`. -/
theorem functionalA_le_of_supportOnSphere_ge {n : ℕ} (hn : 0 < n) (p : ℝ) (φ : PosContSphere n)
    {K : ConvexBody (E n)} {a : ℝ} (ha : 0 < a)
    (hlow : ∀ u : Sphere n, a ≤ supportOnSphere K u) :
    functionalA p φ K ≤
      if p = 0 then vol K * a ^ (-(n : ℝ))
      else vol K * a ^ (-(n : ℝ)) * (invIntegral φ) ^ (-(n : ℝ) / p) := by
  have hK : HasOriginInInterior K := hasOriginInInterior_of_pos_lower_bound ha hlow
  have hVL : 0 ≤ vol K := vol_nonneg K
  have hI0 : 0 < invIntegral φ := invIntegral_pos hn φ
  rcases lt_trichotomy p 0 with hpneg | rfl | hppos
  · have hp0 : p ≠ 0 := hpneg.ne
    simp only [functionalA, hp0, ↓reduceIte]
    have hIp_le : lpSupportIntegral p φ K ≤ a ^ p * invIntegral φ := by
      unfold lpSupportIntegral invIntegral
      rw [← integral_const_mul]
      refine integral_mono
        (integrable_of_continuous_sphere (((continuous_supportOnSphere K).rpow_const fun u =>
          Or.inl (supportOnSphere_pos_of_hasOriginInInterior hK u).ne').div φ.continuous φ.ne_zero))
        (integrable_of_continuous_sphere (continuous_const.mul (φ.continuous.inv₀ φ.ne_zero)))
        fun u => ?_
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos ha (hlow u) hpneg.le)
        (inv_nonneg.mpr (φ.nonneg u))
    have hexp_pos : 0 ≤ -(n : ℝ) / p := by
      have hmp : 0 < -p := neg_pos.mpr hpneg
      have : -(n : ℝ) / p = (n : ℝ) / (-p) := by field_simp [hp0, hmp.ne']
      rw [this]; exact div_nonneg (Nat.cast_nonneg n) hmp.le
    have hpow := Real.rpow_le_rpow (lpSupportIntegral_pos hn p φ hK).le hIp_le hexp_pos
    rw [Real.mul_rpow (Real.rpow_nonneg ha.le p) hI0.le, ← Real.rpow_mul ha.le,
      show p * (-(n : ℝ) / p) = -(n : ℝ) by field_simp [hp0]] at hpow
    calc vol K * (lpSupportIntegral p φ K) ^ (-(n : ℝ) / p)
        ≤ vol K * (a ^ (-(n : ℝ)) * (invIntegral φ) ^ (-(n : ℝ) / p)) :=
          mul_le_mul_of_nonneg_left hpow hVL
      _ = vol K * a ^ (-(n : ℝ)) * (invIntegral φ) ^ (-(n : ℝ) / p) := by ring
  · simp only [↓reduceIte]
    rw [functionalA_zero_eq_theta hn φ hK]
    have : IsProbabilityMeasure (thetaMeasure φ) := isProbabilityMeasure_thetaMeasure hn φ
    have : CompactSpace (Sphere n) := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
    have hlogK : Integrable (fun u => Real.log (supportOnSphere K u)) (thetaMeasure φ) :=
      ((continuous_supportOnSphere K).log fun u =>
        (supportOnSphere_pos_of_hasOriginInInterior hK u).ne').integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hlog_ge : Real.log a ≤ ∫ u : Sphere n, Real.log (supportOnSphere K u) ∂(thetaMeasure φ) := by
      have hc : Real.log a = ∫ _ : Sphere n, Real.log a ∂(thetaMeasure φ) := by
        rw [integral_const, probReal_univ, one_smul]
      rw [hc]
      exact integral_mono (integrable_const _) hlogK fun u => Real.log_le_log ha (hlow u)
    have hexp_le : Real.exp (-(n : ℝ) * ∫ u, Real.log (supportOnSphere K u) ∂(thetaMeasure φ)) ≤
        a ^ (-(n : ℝ)) := by
      rw [Real.rpow_def_of_pos ha, mul_comm (Real.log a) (-(n : ℝ))]
      exact Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
    exact mul_le_mul_of_nonneg_left hexp_le hVL
  · have hp0 : p ≠ 0 := hppos.ne'
    simp only [functionalA, hp0, ↓reduceIte]
    have hIp_ge : a ^ p * invIntegral φ ≤ lpSupportIntegral p φ K := by
      unfold lpSupportIntegral invIntegral
      rw [← integral_const_mul]
      refine integral_mono
        (integrable_of_continuous_sphere (continuous_const.mul (φ.continuous.inv₀ φ.ne_zero)))
        (integrable_of_continuous_sphere (((continuous_supportOnSphere K).rpow_const fun u =>
          Or.inl (supportOnSphere_pos_of_hasOriginInInterior hK u).ne').div φ.continuous φ.ne_zero))
        fun u => ?_
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ha.le (hlow u) hppos.le)
        (inv_nonneg.mpr (φ.nonneg u))
    have hexp_neg : -(n : ℝ) / p ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg n)) hppos.le
    have hpow := Real.rpow_le_rpow_of_nonpos (mul_pos (Real.rpow_pos_of_pos ha p) hI0) hIp_ge hexp_neg
    rw [Real.mul_rpow (Real.rpow_nonneg ha.le p) hI0.le, ← Real.rpow_mul ha.le,
      show p * (-(n : ℝ) / p) = -(n : ℝ) by field_simp [hp0]] at hpow
    calc vol K * (lpSupportIntegral p φ K) ^ (-(n : ℝ) / p)
        ≤ vol K * (a ^ (-(n : ℝ)) * (invIntegral φ) ^ (-(n : ℝ) / p)) :=
          mul_le_mul_of_nonneg_left hpow hVL
      _ = vol K * a ^ (-(n : ℝ)) * (invIntegral φ) ^ (-(n : ℝ) / p) := by ring

/-- Comparison `𝒜_p^φ(K) ≤ C(n, p, φ) · 𝒜_p^1(K)` for `p ≠ 0`, with `C > 0` independent of `K`. -/
theorem exists_const_functionalA_le_one {n : ℕ} (hn : 0 < n) {p : ℝ} (hp0 : p ≠ 0)
    (φ : PosContSphere n) :
    ∃ C > 0, ∀ {K : ConvexBody (E n)}, HasOriginInInterior K →
      functionalA p φ K ≤ C * functionalA p (PosContSphere.one n) K := by
  obtain ⟨m, M, hm, hbounds⟩ := φ.exists_bounds hn
  have hM : 0 < M := by
    have hne : (Set.univ : Set (Sphere n)).Nonempty := by
      let e0 : E n := EuclideanSpace.single ⟨0, hn⟩ 1
      have hnorm : ‖e0‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [e0]
      exact ⟨⟨e0, mem_sphere_zero_iff_norm.mpr hnorm⟩, Set.mem_univ _⟩
    obtain ⟨u0, _⟩ := hne
    exact hm.trans_le ((hbounds u0).1.trans (hbounds u0).2)
  rcases lt_or_gt_of_ne hp0 with hpneg | hppos
  · refine ⟨m ^ ((n : ℝ) / p), Real.rpow_pos_of_pos hm _, fun {K} hK => ?_⟩
    simp only [functionalA, hp0, ↓reduceIte]
    have hIp_le : lpSupportIntegral p φ K ≤ m⁻¹ * lpSupportIntegral p (PosContSphere.one n) K := by
      unfold lpSupportIntegral
      rw [← integral_const_mul]
      refine integral_mono
        (integrable_of_continuous_sphere (((continuous_supportOnSphere K).rpow_const fun u =>
          Or.inl (supportOnSphere_pos_of_hasOriginInInterior hK u).ne').div φ.continuous φ.ne_zero))
        (integrable_of_continuous_sphere (continuous_const.mul
          (((continuous_supportOnSphere K).rpow_const fun u =>
            Or.inl (supportOnSphere_pos_of_hasOriginInInterior hK u).ne').div
            (PosContSphere.one n).continuous (PosContSphere.one n).ne_zero)))
        fun u => ?_
      simp only [PosContSphere.one_apply, div_one]
      rw [div_eq_mul_inv, mul_comm m⁻¹]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ hm (hbounds u).1)
        (Real.rpow_nonneg (supportOnSphere_pos_of_hasOriginInInterior hK u).le p)
    have hexp_pos : 0 ≤ -(n : ℝ) / p := by
      have hmp : 0 < -p := neg_pos.mpr hpneg
      have : -(n : ℝ) / p = (n : ℝ) / (-p) := by field_simp [hp0, hmp.ne']
      rw [this]; exact div_nonneg (Nat.cast_nonneg n) hmp.le
    have hpow := Real.rpow_le_rpow (lpSupportIntegral_pos hn p φ hK).le hIp_le hexp_pos
    rw [Real.mul_rpow (inv_nonneg.mpr hm.le) (lpSupportIntegral_pos hn p (PosContSphere.one n) hK).le,
      Real.inv_rpow hm.le, ← Real.rpow_neg hm.le,
      show -(-(n : ℝ) / p) = (n : ℝ) / p by ring] at hpow
    calc vol K * (lpSupportIntegral p φ K) ^ (-(n : ℝ) / p)
        ≤ vol K * (m ^ ((n : ℝ) / p) *
            (lpSupportIntegral p (PosContSphere.one n) K) ^ (-(n : ℝ) / p)) :=
          mul_le_mul_of_nonneg_left hpow (vol_nonneg K)
      _ = m ^ ((n : ℝ) / p) * (vol K *
            (lpSupportIntegral p (PosContSphere.one n) K) ^ (-(n : ℝ) / p)) := by ring
  · refine ⟨M ^ ((n : ℝ) / p), Real.rpow_pos_of_pos hM _, fun {K} hK => ?_⟩
    simp only [functionalA, hp0, ↓reduceIte]
    have hIp_ge : M⁻¹ * lpSupportIntegral p (PosContSphere.one n) K ≤ lpSupportIntegral p φ K := by
      unfold lpSupportIntegral
      rw [← integral_const_mul]
      refine integral_mono
        (integrable_of_continuous_sphere (continuous_const.mul
          (((continuous_supportOnSphere K).rpow_const fun u =>
            Or.inl (supportOnSphere_pos_of_hasOriginInInterior hK u).ne').div
            (PosContSphere.one n).continuous (PosContSphere.one n).ne_zero)))
        (integrable_of_continuous_sphere (((continuous_supportOnSphere K).rpow_const fun u =>
          Or.inl (supportOnSphere_pos_of_hasOriginInInterior hK u).ne').div φ.continuous φ.ne_zero))
        fun u => ?_
      simp only [PosContSphere.one_apply, div_one]
      rw [div_eq_mul_inv, mul_comm M⁻¹]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (φ.pos u) (hbounds u).2)
        (Real.rpow_nonneg (supportOnSphere_pos_of_hasOriginInInterior hK u).le p)
    have hexp_neg : -(n : ℝ) / p ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg n)) hppos.le
    have hpow := Real.rpow_le_rpow_of_nonpos
      (mul_pos (inv_pos.mpr hM) (lpSupportIntegral_pos hn p (PosContSphere.one n) hK)) hIp_ge hexp_neg
    rw [Real.mul_rpow (inv_nonneg.mpr hM.le) (lpSupportIntegral_pos hn p (PosContSphere.one n) hK).le,
      Real.inv_rpow hM.le, ← Real.rpow_neg hM.le,
      show -(-(n : ℝ) / p) = (n : ℝ) / p by ring] at hpow
    calc vol K * (lpSupportIntegral p φ K) ^ (-(n : ℝ) / p)
        ≤ vol K * (M ^ ((n : ℝ) / p) *
            (lpSupportIntegral p (PosContSphere.one n) K) ^ (-(n : ℝ) / p)) :=
          mul_le_mul_of_nonneg_left hpow (vol_nonneg K)
      _ = M ^ ((n : ℝ) / p) * (vol K *
            (lpSupportIntegral p (PosContSphere.one n) K) ^ (-(n : ℝ) / p)) := by ring

/-- **Logarithmic (`p = 0`) Jensen + Blaschke–Santaló bound** (Lemma 3.5 proof, line 247):
given `s ∈ int L` satisfying Blaschke–Santaló `V(L) V((L - s)°) ≤ V(B)²`,
`ℬ_0^φ(L) ≤ n^n 𝒜_0^φ(L - s) ≤ n^n V(L) (∫ (φ h_{L-s}^n)⁻¹ dσ / ∫ φ⁻¹ dσ) ≤ c_φ`.
(Note: corrects the harmless typographical subscript `h_{L^s}` in the proof of Lemma 3.5 of
arXiv:1911.04534v2 to `h_{L - s}`.) -/
theorem functionalB_zero_le_of_blaschke_santalo {n : ℕ} (hn : 0 < n) (φ : PosContSphere n) :
    ∃ c_φ > 0, ∀ {L : ConvexBody (E n)} {s : E n} (hs : s ∈ interior (L : Set (E n)))
      (f : PosContSphere n),
      (∫ u : Sphere n, supportOnSphere (translate L (-s)) u * f u ∂(sphereMeasure n) =
        (n : ℝ) * vol L) →
      vol L * vol (polarBody (translate L (-s)) (hasOriginInInterior_translate_neg hs)) ≤
        (vol (unitBall n)) ^ 2 →
      functionalB 0 φ L f ≤ c_φ := by
  obtain ⟨m, _, hm, hbounds⟩ := φ.exists_bounds hn
  have hI0 : 0 < invIntegral φ := invIntegral_pos hn φ
  have hVB : 0 < vol (unitBall n) := vol_unitBall_pos n
  refine ⟨(n : ℝ) ^ (n + 1) * (vol (unitBall n)) ^ 2 / (m * invIntegral φ), by positivity, ?_⟩
  intro L s hs f hV1 hBS
  have hLs : HasOriginInInterior (translate L (-s)) := hasOriginInInterior_translate_neg hs
  have hstep1 : functionalB 0 φ L f ≤ (n : ℝ) ^ n * functionalA 0 φ (translate L (-s)) :=
    holder_jensen_le hn zero_lt_one φ hs f hV1
  -- Jensen step on `𝒜_0^φ(L - s)`.
  have hstep2 : functionalA 0 φ (translate L (-s)) ≤
      vol L * ((∫ u : Sphere n, (φ u)⁻¹ * (supportOnSphere (translate L (-s)) u) ^ (-(n : ℝ))
        ∂(sphereMeasure n)) / invIntegral φ) := by
    rw [functionalA_zero_eq_theta hn φ hLs, vol_translate]
    let g : Sphere n → ℝ := fun u => -(n : ℝ) * Real.log (supportOnSphere (translate L (-s)) u)
    have hg_c : Continuous g :=
      continuous_const.mul ((continuous_supportOnSphere (translate L (-s))).log fun u =>
        (supportOnSphere_pos_of_hasOriginInInterior hLs u).ne')
    have hJ := exp_integral_theta_le hn φ hg_c
    rw [integral_const_mul] at hJ
    have hexp_eq : (fun u : Sphere n => Real.exp (g u)) =
        fun u => (supportOnSphere (translate L (-s)) u) ^ (-(n : ℝ)) := by
      funext u
      rw [Real.rpow_def_of_pos (supportOnSphere_pos_of_hasOriginInInterior hLs u), mul_comm]
    rw [hexp_eq, integral_thetaMeasure hn φ
      ((continuous_supportOnSphere (translate L (-s))).rpow_const fun u =>
        Or.inl (supportOnSphere_pos_of_hasOriginInInterior hLs u).ne')] at hJ
    exact mul_le_mul_of_nonneg_left hJ (vol_nonneg L)
  -- Bound `(φ u)⁻¹ ≤ m⁻¹` and invoke `vol_polarBody` + Blaschke–Santaló.
  have hstep3 : ∫ u : Sphere n, (φ u)⁻¹ * (supportOnSphere (translate L (-s)) u) ^ (-(n : ℝ))
      ∂(sphereMeasure n) ≤
      m⁻¹ * ((n : ℝ) * vol (polarBody (translate L (-s)) hLs)) := by
    have hpol := vol_polarBody hn hLs
    have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
    have hpol' : (n : ℝ) * vol (polarBody (translate L (-s)) hLs) =
        ∫ u : Sphere n, (supportOnSphere (translate L (-s)) u) ^ (-(n : ℝ)) ∂(sphereMeasure n) := by
      rw [hpol]; field_simp [hn0]
    rw [hpol', ← integral_const_mul]
    refine integral_mono
      (integrable_of_continuous_sphere ((φ.continuous.inv₀ φ.ne_zero).mul
        ((continuous_supportOnSphere (translate L (-s))).rpow_const fun u =>
          Or.inl (supportOnSphere_pos_of_hasOriginInInterior hLs u).ne')))
      (integrable_of_continuous_sphere (continuous_const.mul
        ((continuous_supportOnSphere (translate L (-s))).rpow_const fun u =>
          Or.inl (supportOnSphere_pos_of_hasOriginInInterior hLs u).ne')))
      fun u => mul_le_mul_of_nonneg_right (inv_anti₀ hm (hbounds u).1)
        (Real.rpow_nonneg (supportOnSphere_pos_of_hasOriginInInterior hLs u).le _)
  have hstep4 : (n : ℝ) ^ n * (vol L *
      ((m⁻¹ * ((n : ℝ) * vol (polarBody (translate L (-s)) hLs))) / invIntegral φ)) ≤
      (n : ℝ) ^ (n + 1) * (vol (unitBall n)) ^ 2 / (m * invIntegral φ) := by
    have hnn : (n : ℝ) ^ n * (n : ℝ) = (n : ℝ) ^ (n + 1) := by rw [pow_succ]
    have hrew : (n : ℝ) ^ n * (vol L *
        ((m⁻¹ * ((n : ℝ) * vol (polarBody (translate L (-s)) hLs))) / invIntegral φ)) =
        (n : ℝ) ^ (n + 1) * (vol L * vol (polarBody (translate L (-s)) hLs)) /
          (m * invIntegral φ) := by
      rw [← hnn]; field_simp [hm.ne', hI0.ne']
    rw [hrew]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hBS (pow_nonneg (Nat.cast_nonneg n) (n + 1)))
      (mul_pos hm hI0).le
  calc functionalB 0 φ L f
      ≤ (n : ℝ) ^ n * functionalA 0 φ (translate L (-s)) := hstep1
    _ ≤ (n : ℝ) ^ n * (vol L * ((∫ u, (φ u)⁻¹ * (supportOnSphere (translate L (-s)) u) ^ (-(n : ℝ))
          ∂(sphereMeasure n)) / invIntegral φ)) :=
        mul_le_mul_of_nonneg_left hstep2 (pow_nonneg (Nat.cast_nonneg n) n)
    _ ≤ (n : ℝ) ^ n * (vol L * ((m⁻¹ * ((n : ℝ) * vol (polarBody (translate L (-s)) hLs))) /
          invIntegral φ)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hstep3 hI0.le) (vol_nonneg L))
          (pow_nonneg (Nat.cast_nonneg n) n)
    _ ≤ (n : ℝ) ^ (n + 1) * (vol (unitBall n)) ^ 2 / (m * invIntegral φ) := hstep4

end

end CurvatureImageIterations
