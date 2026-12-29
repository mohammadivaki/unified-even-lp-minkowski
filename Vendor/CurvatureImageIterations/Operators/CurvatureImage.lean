module

public import CurvatureImageIterations.Functionals.HolderJensen

@[expose] public section

/-!
# Curvature Image Operators, Equation (3.3), Lemma 3.5, and Affine Estimates

This module formalizes Section 2, Section 3, and the Introduction's `p = -n` affine estimates of
Mohammad N. Ivaki's *Iterations of curvature images* (Mathematika 66 (2020), 640–648):

* `MixedVolumeContext n`: classical mixed-volume interface (Section 2: `V₁`, Minkowski mixed
  volume inequality with equality iff homothetic, Minkowski uniqueness up to translation).
* `CurvatureImageAssumption`: the three cases of Assumption 3.1.
* `CurvatureImageOp`: Definition 3.2 of `Λ_p^φ`, with **uniqueness proved** from Minkowski
  uniqueness + our Mathlib-native `unique_translation_integral_zero`.
* **Equation (3.3)**: `V(Λ_p^φ K) ≤ V(K)` with equality iff `Λ_p^φ K = K`.
* **Fixed points**: `Λ_p^φ L = L` solves the `L_p` Minkowski equation `φ h_L^{1-p} f_L = const` (1.1).
* **Lemma 3.5** (parts 1, 2, 3, plus uniform positive lower volume bound for general `K ∈ 𝒦_o`).
* **Introduction `p = -n` estimates** (lines 84–98): monotonicity of `Ω`, volume product inequality,
  affine isoperimetric inequality, and inductive volume bounds along `Λ^i K`.
-/

open scoped RealInnerProductSpace Pointwise Topology ENNReal NNReal
open Set Metric Filter MeasureTheory

namespace CurvatureImageIterations

noncomputable section

/-! ### Classical mixed volume and curvature function interface (Section 2) -/

/-- Classical mixed volume `V₁(K, L)` and Minkowski theorems on `ℝⁿ` (Section 2). -/
structure MixedVolumeContext (n : ℕ) where
  /-- First mixed volume `V₁(K, L)`. -/
  V₁ : ConvexBody (E n) → ConvexBody (E n) → ℝ
  /-- `V₁(K, K - x) = V(K)` for any `K ∈ 𝒦_o` and `x ∈ int K` (translation invariance of `V₁`). -/
  V₁_self_translate : ∀ {K : ConvexBody (E n)} {x : E n},
    x ∈ interior (K : Set (E n)) → V₁ K (translate K (-x)) = vol K
  /-- Minkowski's mixed volume inequality: `V(K)^{n-1} V(L) ≤ V₁(K, L)^n`. -/
  minkowski_ineq : ∀ {K L : ConvexBody (E n)},
    HasOriginInInterior K → HasOriginInInterior L →
    (vol K) ^ (n - 1) * vol L ≤ (V₁ K L) ^ n
  /-- Equality case of Minkowski's mixed volume inequality: `K` and `L` are homothetic. -/
  minkowski_eq_iff : ∀ {K L : ConvexBody (E n)},
    HasOriginInInterior K → HasOriginInInterior L →
    ((V₁ K L) ^ n = (vol K) ^ (n - 1) * vol L ↔
      ∃ c : ℝ, 0 < c ∧ ∃ x₀ : E n, L = translate (c • K) x₀)
  /-- Minkowski's uniqueness theorem: two bodies with the same curvature function differ by a
  translation. -/
  minkowski_unique : ∀ {K₁ K₂ : ConvexBody (E n)} {f : PosContSphere n},
    HasOriginInInterior K₁ → HasOriginInInterior K₂ →
    (∀ L : ConvexBody (E n), HasOriginInInterior L →
      V₁ K₁ L = (1 / (n : ℝ)) * ∫ u : Sphere n, supportOnSphere L u * f u ∂(sphereMeasure n)) →
    (∀ L : ConvexBody (E n), HasOriginInInterior L →
      V₁ K₂ L = (1 / (n : ℝ)) * ∫ u : Sphere n, supportOnSphere L u * f u ∂(sphereMeasure n)) →
    ∃ x₀ : E n, K₂ = translate K₁ x₀

/-- `K ∈ ℱ` has positive continuous curvature function `f ∈ C⁺(𝕊ⁿ⁻¹)` (Section 2). -/
def MixedVolumeContext.HasCurvatureFn {n : ℕ} (ctx : MixedVolumeContext n)
    (K : ConvexBody (E n)) (f : PosContSphere n) : Prop :=
  ∀ L : ConvexBody (E n), HasOriginInInterior L →
    ctx.V₁ K L = (1 / (n : ℝ)) * ∫ u : Sphere n, supportOnSphere L u * f u ∂(sphereMeasure n)

theorem MixedVolumeContext.integral_support_mul_curvatureFn {n : ℕ} (hn : 0 < n)
    (ctx : MixedVolumeContext n) {L : ConvexBody (E n)} {x : E n}
    (hx : x ∈ interior (L : Set (E n))) {f : PosContSphere n}
    (hf : ctx.HasCurvatureFn L f) :
    ∫ u : Sphere n, supportOnSphere (translate L (-x)) u * f u ∂(sphereMeasure n) =
      (n : ℝ) * vol L := by
  have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have h1 := hf (translate L (-x)) (hasOriginInInterior_translate_neg hx)
  rw [ctx.V₁_self_translate hx] at h1
  have hmul := congrArg (fun t => (n : ℝ) * t) h1
  rw [← mul_assoc, mul_one_div_cancel hn0, one_mul] at hmul
  exact hmul.symm

theorem MixedVolumeContext.V₁_curvatureImage_self {n : ℕ} (hn : 0 < n)
    (ctx : MixedVolumeContext n) {p : ℝ} {φ : PosContSphere n}
    {K K_img : ConvexBody (E n)} (hK : HasOriginInInterior K)
    (hcurv : ctx.HasCurvatureFn K_img (curvatureImageFn hn p φ K hK)) :
    ctx.V₁ K_img K = vol K := by
  have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hI : lpSupportIntegral p φ K ≠ 0 := (lpSupportIntegral_pos hn p φ hK).ne'
  rw [hcurv K hK]
  have heq : (fun u : Sphere n => supportOnSphere K u * curvatureImageFn hn p φ K hK u) =
      fun u => (vol K / ((1 / (n : ℝ)) * lpSupportIntegral p φ K)) *
        ((supportOnSphere K u) ^ p / φ u) := by
    funext u
    have hu : 0 < supportOnSphere K u := supportOnSphere_pos_of_hasOriginInInterior hK u
    simp only [curvatureImageFn]
    have hpow : supportOnSphere K u * (supportOnSphere K u) ^ (p - 1) = (supportOnSphere K u) ^ p := by
      conv_lhs => arg 1; rw [← Real.rpow_one (supportOnSphere K u)]
      rw [← Real.rpow_add hu, add_sub_cancel]
    calc supportOnSphere K u *
            (vol K / (1 / (n : ℝ) * lpSupportIntegral p φ K) * ((supportOnSphere K u) ^ (p - 1) / φ u))
        = vol K / (1 / (n : ℝ) * lpSupportIntegral p φ K) *
            ((supportOnSphere K u * (supportOnSphere K u) ^ (p - 1)) / φ u) := by ring
      _ = vol K / (1 / (n : ℝ) * lpSupportIntegral p φ K) * ((supportOnSphere K u) ^ p / φ u) := by
          rw [hpow]
  rw [heq, integral_const_mul]
  change (1 / (n : ℝ)) * (vol K / ((1 / (n : ℝ)) * lpSupportIntegral p φ K) * lpSupportIntegral p φ K) =
    vol K
  field_simp [hn0, hI]

/-! ### Assumption 3.1 and Definition 3.2 (Curvature image operator `Λ_p^φ`) -/

/-- **Assumption 3.1** (three admissible regimes for `(p, φ, K)`). -/
inductive CurvatureImageAssumption (n : ℕ) (p : ℝ) (φ : PosContSphere n)
    (K : ConvexBody (E n)) : Prop
  | even_sym (hp_lo : -(n : ℝ) < p) (hp1 : p ≠ 1)
      (hφ_even : φ.IsEven) (hK_sym : IsOriginSymmetric K) (hK_int : HasOriginInInterior K)
  | non_even (hp_lo : -(n : ℝ) < p) (hp_hi : p ≤ -(n : ℝ) + 1)
      (hK_int : HasOriginInInterior K) (hK_cent : SatisfiesCentroidCond p φ K)
  | isotropic (hp_lo : -(n : ℝ) ≤ p) (hp1 : p ≠ 1) (hφ_one : φ = PosContSphere.one n)
      (hK_int : HasOriginInInterior K) (hK_cent : SatisfiesCentroidCond p φ K)

theorem CurvatureImageAssumption.hasOriginInInterior {n : ℕ} {p : ℝ} {φ : PosContSphere n}
    {K : ConvexBody (E n)} (h : CurvatureImageAssumption n p φ K) :
    HasOriginInInterior K := by
  cases h with
  | even_sym _ _ _ _ hK => exact hK
  | non_even _ _ hK _ => exact hK
  | isotropic _ _ _ hK _ => exact hK

theorem CurvatureImageAssumption.p_ne_one {n : ℕ} (hn : 0 < n) {p : ℝ} {φ : PosContSphere n}
    {K : ConvexBody (E n)} (h : CurvatureImageAssumption n p φ K) : p ≠ 1 := by
  cases h with
  | even_sym _ hp1 _ _ _ => exact hp1
  | non_even _ hp_hi _ _ =>
    have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    linarith
  | isotropic _ hp1 _ _ _ => exact hp1

theorem CurvatureImageAssumption.satisfiesCentroidCond {n : ℕ} {p : ℝ} {φ : PosContSphere n}
    {K : ConvexBody (E n)} (h : CurvatureImageAssumption n p φ K) :
    SatisfiesCentroidCond p φ K := by
  cases h with
  | even_sym _ _ hφ hK _ => exact satisfiesCentroidCond_of_even_symmetric p hφ hK
  | non_even _ _ _ hc => exact hc
  | isotropic _ _ _ _ hc => exact hc

/-- **Definition 3.2**: the curvature image operator `Λ_p^φ : ConvexBody (E n) → ConvexBody (E n)`,
characterized by its curvature function (3.1) and centroid condition (3.2) (existence follows
from Minkowski's existence theorem and [Ivaki2016, Lemma 3.1]). -/
structure CurvatureImageOp {n : ℕ} (hn : 0 < n) (ctx : MixedVolumeContext n)
    (p : ℝ) (φ : PosContSphere n) where
  /-- The operator `K ↦ Λ_p^φ K`. -/
  op : ConvexBody (E n) → ConvexBody (E n)
  /-- `Λ_p^φ K ∈ 𝒦_o` whenever `K ∈ 𝒦_o` satisfies the centering condition. -/
  op_hasOriginInInterior : ∀ {K : ConvexBody (E n)},
    HasOriginInInterior K → SatisfiesCentroidCond p φ K → HasOriginInInterior (op K)
  /-- Eq. (3.1): curvature function of `Λ_p^φ K`. -/
  op_hasCurvatureFn : ∀ {K : ConvexBody (E n)} (hK : HasOriginInInterior K),
    SatisfiesCentroidCond p φ K →
    ctx.HasCurvatureFn (op K) (curvatureImageFn hn p φ K hK)
  /-- Eq. (3.2): integral normalization of `Λ_p^φ K`. -/
  op_centroid : ∀ {K : ConvexBody (E n)},
    HasOriginInInterior K → SatisfiesCentroidCond p φ K → SatisfiesCentroidCond p φ (op K)
  /-- Preservation of origin-symmetry when `φ` is even and `K ∈ 𝒦_e`. -/
  op_symmetric : φ.IsEven → ∀ {K : ConvexBody (E n)},
    IsOriginSymmetric K → HasOriginInInterior K → IsOriginSymmetric (op K)

/-- **Uniqueness in Definition 3.2 (Remark 3.3)**:
for any `p ≠ 1`, there is at most one body `M ∈ 𝒦_o` satisfying (3.1) and (3.2). -/
theorem curvatureImage_unique {n : ℕ} (hn : 0 < n) (ctx : MixedVolumeContext n)
    {p : ℝ} (hp1 : p ≠ 1) (φ : PosContSphere n)
    {K M₁ M₂ : ConvexBody (E n)} (hK : HasOriginInInterior K)
    (hM₁ : HasOriginInInterior M₁) (hM₂ : HasOriginInInterior M₂)
    (hf₁ : ctx.HasCurvatureFn M₁ (curvatureImageFn hn p φ K hK))
    (hf₂ : ctx.HasCurvatureFn M₂ (curvatureImageFn hn p φ K hK))
    (hc₁ : SatisfiesCentroidCond p φ M₁) (hc₂ : SatisfiesCentroidCond p φ M₂) :
    M₁ = M₂ := by
  obtain ⟨x₀, hx₀⟩ := ctx.minkowski_unique hM₁ hM₂ hf₁ hf₂
  subst hx₀
  have hx0 : x₀ = 0 := unique_translation_integral_zero hp1 φ.continuous φ.pos hM₁ hM₂ hc₁ hc₂
  simp [hx0]

/-! ### Iteration invariants for `(Λ_p^φ)^i K` -/

theorem iterate_hasOriginInInterior {n : ℕ} {hn : 0 < n} {ctx : MixedVolumeContext n}
    {p : ℝ} {φ : PosContSphere n} (Λ : CurvatureImageOp hn ctx p φ)
    {K : ConvexBody (E n)} (hK : HasOriginInInterior K) (hc : SatisfiesCentroidCond p φ K) :
    ∀ i : ℕ, HasOriginInInterior (Λ.op^[i] K) ∧ SatisfiesCentroidCond p φ (Λ.op^[i] K) := by
  intro i
  induction i with
  | zero => exact ⟨hK, hc⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨Λ.op_hasOriginInInterior ih.1 ih.2, Λ.op_centroid ih.1 ih.2⟩

theorem iterate_isOriginSymmetric {n : ℕ} {hn : 0 < n} {ctx : MixedVolumeContext n}
    {p : ℝ} {φ : PosContSphere n} (Λ : CurvatureImageOp hn ctx p φ)
    (hφ_even : φ.IsEven) {K : ConvexBody (E n)}
    (hK_sym : IsOriginSymmetric K) (hK_int : HasOriginInInterior K) :
    ∀ i : ℕ, IsOriginSymmetric (Λ.op^[i] K) ∧ HasOriginInInterior (Λ.op^[i] K) := by
  intro i
  induction i with
  | zero => exact ⟨hK_sym, hK_int⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hc : SatisfiesCentroidCond p φ (Λ.op^[k] K) :=
      satisfiesCentroidCond_of_even_symmetric p hφ_even ih.1
    exact ⟨Λ.op_symmetric hφ_even ih.1 ih.2, Λ.op_hasOriginInInterior ih.2 hc⟩

/-! ### Equation (3.3): Volume monotonicity and fixed-point equality case -/

/-- **Equation (3.3)** (`\eqref{key}`): `V(Λ_p^φ K) ≤ V(K)` for `n ≥ 2`. -/
theorem vol_curvatureImage_le {n : ℕ} (hn2 : 2 ≤ n) (ctx : MixedVolumeContext n)
    {p : ℝ} {φ : PosContSphere n}
    (Λ : CurvatureImageOp (Nat.lt_of_lt_of_le (by decide) hn2) ctx p φ)
    {K : ConvexBody (E n)} (hK : HasOriginInInterior K) (hc : SatisfiesCentroidCond p φ K) :
    vol (Λ.op K) ≤ vol K := by
  have hn : 0 < n := Nat.lt_of_lt_of_le (by decide) hn2
  have himg : HasOriginInInterior (Λ.op K) := Λ.op_hasOriginInInterior hK hc
  have hV1 : ctx.V₁ (Λ.op K) K = vol K :=
    ctx.V₁_curvatureImage_self hn hK (Λ.op_hasCurvatureFn hK hc)
  have hmink := ctx.minkowski_ineq himg hK
  rw [hV1] at hmink
  have hVK : 0 < vol K := vol_pos_of_hasOriginInInterior hK
  have hVimg : 0 < vol (Λ.op K) := vol_pos_of_hasOriginInInterior himg
  have hpow_le : (vol (Λ.op K)) ^ (n - 1) ≤ (vol K) ^ (n - 1) := by
    have hKn : (vol K) ^ n = (vol K) ^ (n - 1) * vol K := by
      cases n with
      | zero => omega
      | succ k => simp [pow_succ]
    rw [hKn] at hmink
    exact le_of_mul_le_mul_right hmink hVK
  have hn1 : 0 < n - 1 := Nat.sub_pos_of_lt (Nat.lt_of_lt_of_le (by decide) hn2)
  exact le_of_pow_le_pow_left₀ hn1.ne' hVK.le hpow_le

/-- **Equality case of Equation (3.3)**: for `n ≥ 2` and `p ≠ 1`,
`V(Λ_p^φ K) = V(K)` if and only if `Λ_p^φ K = K`. -/
theorem vol_curvatureImage_eq_iff {n : ℕ} (hn2 : 2 ≤ n) (ctx : MixedVolumeContext n)
    {p : ℝ} (hp1 : p ≠ 1) {φ : PosContSphere n}
    (Λ : CurvatureImageOp (Nat.lt_of_lt_of_le (by decide) hn2) ctx p φ)
    {K : ConvexBody (E n)} (hK : HasOriginInInterior K) (hc : SatisfiesCentroidCond p φ K) :
    vol (Λ.op K) = vol K ↔ Λ.op K = K := by
  constructor
  · intro heq
    have hn : 0 < n := Nat.lt_of_lt_of_le (by decide) hn2
    have himg : HasOriginInInterior (Λ.op K) := Λ.op_hasOriginInInterior hK hc
    have hV1 : ctx.V₁ (Λ.op K) K = vol K :=
      ctx.V₁_curvatureImage_self hn hK (Λ.op_hasCurvatureFn hK hc)
    have hMinkEq : (ctx.V₁ (Λ.op K) K) ^ n = (vol (Λ.op K)) ^ (n - 1) * vol K := by
      rw [hV1, heq]
      cases n with
      | zero => omega
      | succ k => simp [pow_succ]
    obtain ⟨c, hcpos, x₀, hx₀⟩ := (ctx.minkowski_eq_iff himg hK).mp hMinkEq
    -- Since `K = translate (c • Λ.op K) x₀` and `vol K = vol (Λ.op K)`, we get `c = 1`.
    have hc1 : c = 1 := by
      have hvolK : vol K = c ^ n * vol (Λ.op K) := by
        conv_lhs => rw [hx₀]
        rw [vol_translate, vol_smul_of_nonneg hcpos.le]
      have hVpos : 0 < vol (Λ.op K) := vol_pos_of_hasOriginInInterior himg
      have hcn : c ^ n = 1 := by
        have : c ^ n * vol (Λ.op K) = 1 * vol (Λ.op K) := by linarith
        exact mul_right_cancel₀ hVpos.ne' this
      have h1 : c ^ n = 1 ^ n := by simpa using hcn
      exact le_antisymm
        (le_of_pow_le_pow_left₀ hn.ne' zero_le_one h1.le)
        (le_of_pow_le_pow_left₀ hn.ne' hcpos.le h1.ge)
    rw [hc1, one_smul] at hx₀
    -- Both `Λ.op K` and `K = translate (Λ.op K) x₀` satisfy (3.2), so `x₀ = 0`!
    have hcent_img : SatisfiesCentroidCond p φ (Λ.op K) := Λ.op_centroid hK hc
    have hx0_zero : x₀ = 0 := unique_translation_integral_zero hp1 φ.continuous φ.pos himg
      (hx₀ ▸ hK) hcent_img (hx₀ ▸ hc)
    rw [hx0_zero, translate_zero] at hx₀
    exact hx₀.symm
  · intro heq; rw [heq]

/-- Any fixed point `L = Λ_p^φ L` solves the `L_p` Minkowski problem (1.1) with positive constant
`c = V(L) / ((1/n) ∫ h_L^p / φ dσ)`. -/
theorem fixed_point_solves_lp_minkowski {n : ℕ} (hn : 0 < n) (ctx : MixedVolumeContext n)
    {p : ℝ} {φ : PosContSphere n} (Λ : CurvatureImageOp hn ctx p φ)
    {L : ConvexBody (E n)} (hL : HasOriginInInterior L) (hc : SatisfiesCentroidCond p φ L)
    (hfix : Λ.op L = L) :
    ∃ f_L : PosContSphere n, ∃ c > 0,
      ctx.HasCurvatureFn L f_L ∧
      ∀ u : Sphere n, φ u * (supportOnSphere L u) ^ (1 - p) * f_L u = c := by
  let f_L := curvatureImageFn hn p φ L hL
  let c : ℝ := vol L / ((1 / (n : ℝ)) * lpSupportIntegral p φ L)
  have hcpos : 0 < c :=
    div_pos (vol_pos_of_hasOriginInInterior hL)
      (mul_pos (div_pos one_pos (Nat.cast_pos.mpr hn)) (lpSupportIntegral_pos hn p φ hL))
  refine ⟨f_L, c, hcpos, hfix ▸ Λ.op_hasCurvatureFn hL hc, fun u => ?_⟩
  have hu : 0 < supportOnSphere L u := supportOnSphere_pos_of_hasOriginInInterior hL u
  have hpow : (supportOnSphere L u) ^ (1 - p) * (supportOnSphere L u) ^ (p - 1) = 1 := by
    rw [← Real.rpow_add hu, show (1 - p) + (p - 1) = 0 by ring, Real.rpow_zero]
  simp only [f_L, curvatureImageFn, c]
  have hφ0 : φ u ≠ 0 := φ.ne_zero u
  calc φ u * (supportOnSphere L u) ^ (1 - p) *
          (vol L / (1 / (n : ℝ) * lpSupportIntegral p φ L) * ((supportOnSphere L u) ^ (p - 1) / φ u))
      = vol L / (1 / (n : ℝ) * lpSupportIntegral p φ L) *
          ((supportOnSphere L u) ^ (1 - p) * (supportOnSphere L u) ^ (p - 1)) * (φ u / φ u) := by ring
    _ = vol L / (1 / (n : ℝ) * lpSupportIntegral p φ L) := by
        rw [hpow, div_self hφ0, mul_one, mul_one]

/-- Volume is nonincreasing along iterates: `V((Λ_p^φ)^{i+1} K) ≤ V((Λ_p^φ)^i K)`. -/
theorem vol_iterate_antitone {n : ℕ} (hn2 : 2 ≤ n) (ctx : MixedVolumeContext n)
    {p : ℝ} {φ : PosContSphere n}
    (Λ : CurvatureImageOp (Nat.lt_of_lt_of_le (by decide) hn2) ctx p φ)
    {K : ConvexBody (E n)} (hK : HasOriginInInterior K) (hc : SatisfiesCentroidCond p φ K) :
    Antitone (fun i => vol (Λ.op^[i] K)) := by
  refine antitone_nat_of_succ_le fun i => ?_
  rw [Function.iterate_succ_apply']
  have hi := iterate_hasOriginInInterior Λ hK hc i
  exact vol_curvatureImage_le hn2 ctx Λ hi.1 hi.2

theorem vol_iterate_le_initial {n : ℕ} (hn2 : 2 ≤ n) (ctx : MixedVolumeContext n)
    {p : ℝ} {φ : PosContSphere n}
    (Λ : CurvatureImageOp (Nat.lt_of_lt_of_le (by decide) hn2) ctx p φ)
    {K : ConvexBody (E n)} (hK : HasOriginInInterior K) (hc : SatisfiesCentroidCond p φ K)
    (i : ℕ) :
    vol (Λ.op^[i] K) ≤ vol K := by
  have h := vol_iterate_antitone hn2 ctx Λ hK hc (Nat.zero_le i)
  simpa using h

/-! ### Lemma 3.5: Monotonicity of `𝒜_p^φ`, `Ω_p^φ`, and uniform volume bounds -/

/-- **Lemma 3.5 (1)**: for `n ≥ 2` and `p < 1`,
`𝒜_p^φ(K) ≤ (V(Λ_p^φ K) / V(K))^{n-1} 𝒜_p^φ(Λ_p^φ K) ≤ 𝒜_p^φ(Λ_p^φ K)`. -/
theorem lemma_3_3_part1 {n : ℕ} (hn2 : 2 ≤ n) (ctx : MixedVolumeContext n)
    {p : ℝ} (hp : p < 1) {φ : PosContSphere n}
    (Λ : CurvatureImageOp (Nat.lt_of_lt_of_le (by decide) hn2) ctx p φ)
    {K : ConvexBody (E n)} (hK : HasOriginInInterior K) (hc : SatisfiesCentroidCond p φ K) :
    functionalA p φ K ≤ (vol (Λ.op K) / vol K) ^ (n - 1) * functionalA p φ (Λ.op K) ∧
    (vol (Λ.op K) / vol K) ^ (n - 1) * functionalA p φ (Λ.op K) ≤ functionalA p φ (Λ.op K) := by
  have hn : 0 < n := Nat.lt_of_lt_of_le (by decide) hn2
  have himg : HasOriginInInterior (Λ.op K) := Λ.op_hasOriginInInterior hK hc
  have hVK : 0 < vol K := vol_pos_of_hasOriginInInterior hK
  have hVimg : 0 < vol (Λ.op K) := vol_pos_of_hasOriginInInterior himg
  have hkid := key_identity hn hp.ne φ hK himg
  have hV1_img : ∫ u : Sphere n, supportOnSphere (translate (Λ.op K) (-0)) u *
      curvatureImageFn hn p φ K hK u ∂(sphereMeasure n) = (n : ℝ) * vol (Λ.op K) :=
    ctx.integral_support_mul_curvatureFn hn (x := 0) himg (Λ.op_hasCurvatureFn hK hc)
  have hhold := holder_jensen_le hn hp φ (x := 0) himg (curvatureImageFn hn p φ K hK) hV1_img
  rw [neg_zero, translate_zero, hkid] at hhold
  have hn_pos : 0 < (n : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr hn) n
  have h1 : (vol K / vol (Λ.op K)) ^ (n - 1) * functionalA p φ K ≤ functionalA p φ (Λ.op K) :=
    le_of_mul_le_mul_left (by linarith) hn_pos
  have hratio_pos : 0 < (vol (Λ.op K) / vol K) ^ (n - 1) := pow_pos (div_pos hVimg hVK) (n - 1)
  have hcancel : (vol (Λ.op K) / vol K) ^ (n - 1) * (vol K / vol (Λ.op K)) ^ (n - 1) = 1 := by
    rw [← mul_pow, div_mul_div_cancel₀ hVK.ne', div_self hVimg.ne', one_pow]
  have hpart1 : functionalA p φ K ≤ (vol (Λ.op K) / vol K) ^ (n - 1) * functionalA p φ (Λ.op K) := by
    have hmul := mul_le_mul_of_nonneg_left h1 hratio_pos.le
    calc functionalA p φ K
        = ((vol (Λ.op K) / vol K) ^ (n - 1) * (vol K / vol (Λ.op K)) ^ (n - 1)) * functionalA p φ K := by
          rw [hcancel, one_mul]
      _ = (vol (Λ.op K) / vol K) ^ (n - 1) * ((vol K / vol (Λ.op K)) ^ (n - 1) * functionalA p φ K) := by ring
      _ ≤ (vol (Λ.op K) / vol K) ^ (n - 1) * functionalA p φ (Λ.op K) := hmul
  have hvol_le : vol (Λ.op K) ≤ vol K := vol_curvatureImage_le hn2 ctx Λ hK hc
  have hratio_le1 : (vol (Λ.op K) / vol K) ^ (n - 1) ≤ 1 :=
    pow_le_one₀ (div_nonneg hVimg.le hVK.le) ((div_le_one hVK).mpr hvol_le)
  have hpart2 : (vol (Λ.op K) / vol K) ^ (n - 1) * functionalA p φ (Λ.op K) ≤
      functionalA p φ (Λ.op K) := by
    calc (vol (Λ.op K) / vol K) ^ (n - 1) * functionalA p φ (Λ.op K)
        ≤ 1 * functionalA p φ (Λ.op K) :=
          mul_le_mul_of_nonneg_right hratio_le1 (functionalA_pos hn p φ himg).le
      _ = functionalA p φ (Λ.op K) := one_mul _
  exact ⟨hpart1, hpart2⟩

/-- `i ↦ 𝒜_p^φ((Λ_p^φ)^i K)` is monotone nondecreasing for `p < 1`. -/
theorem functionalA_iterate_monotone {n : ℕ} (hn2 : 2 ≤ n) (ctx : MixedVolumeContext n)
    {p : ℝ} (hp : p < 1) {φ : PosContSphere n}
    (Λ : CurvatureImageOp (Nat.lt_of_lt_of_le (by decide) hn2) ctx p φ)
    {K : ConvexBody (E n)} (hK : HasOriginInInterior K) (hc : SatisfiesCentroidCond p φ K) :
    Monotone (fun i => functionalA p φ (Λ.op^[i] K)) := by
  refine monotone_nat_of_le_succ fun i => ?_
  rw [Function.iterate_succ_apply']
  have hi := iterate_hasOriginInInterior Λ hK hc i
  have h := lemma_3_3_part1 hn2 ctx hp Λ hi.1 hi.2
  exact h.1.trans h.2

/-- **Lemma 3.5 (2) for `p ≠ 0, p < 1`**:
`Ω_p^φ(K)^{n(p-1)/(p(n-1))} ≤ Ω_p^φ(Λ_p^φ K)^{n(p-1)/(p(n-1))}`. -/
theorem lemma_3_3_part2_ne_zero {n : ℕ} (hn2 : 2 ≤ n) (ctx : MixedVolumeContext n)
    {p : ℝ} (hp : p < 1) (hp0 : p ≠ 0) {φ : PosContSphere n}
    (Λ : CurvatureImageOp (Nat.lt_of_lt_of_le (by decide) hn2) ctx p φ)
    {K : ConvexBody (E n)} (hK : HasOriginInInterior K) (hc : SatisfiesCentroidCond p φ K)
    {f_K : PosContSphere n} (hfK : ctx.HasCurvatureFn K f_K) :
    (functionalOmega p φ f_K) ^ ((n : ℝ) * (p - 1) / (p * ((n : ℝ) - 1))) ≤
      (functionalOmega p φ (curvatureImageFn (Nat.lt_of_lt_of_le (by decide) hn2) p φ K hK)) ^
        ((n : ℝ) * (p - 1) / (p * ((n : ℝ) - 1))) := by
  have hn : 0 < n := Nat.lt_of_lt_of_le (by decide) hn2
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn2; linarith
  have himg : HasOriginInInterior (Λ.op K) := Λ.op_hasOriginInInterior hK hc
  have hVK : 0 < vol K := vol_pos_of_hasOriginInInterior hK
  have hVimg : 0 < vol (Λ.op K) := vol_pos_of_hasOriginInInterior himg
  have hkid := key_identity hn hp.ne φ hK himg
  have hV1K : ∫ u : Sphere n, supportOnSphere (translate K (-0)) u * f_K u ∂(sphereMeasure n) =
      (n : ℝ) * vol K := ctx.integral_support_mul_curvatureFn hn (x := 0) hK hfK
  have hhold := holder_jensen_le hn hp φ (x := 0) hK f_K hV1K
  rw [neg_zero, translate_zero] at hhold
  -- Combine `ℬ(K) ≤ n^n 𝒜(K)` with `ℬ(Λ K) = n^n (V(K)/V(Λ K))^{n-1} 𝒜(K)`.
  have hB_le : (vol K / vol (Λ.op K)) ^ (n - 1) * functionalB p φ K f_K ≤
      functionalB p φ (Λ.op K) (curvatureImageFn hn p φ K hK) := by
    rw [hkid]
    have hmul := mul_le_mul_of_nonneg_left hhold (pow_nonneg (div_nonneg hVK.le hVimg.le) (n - 1))
    linarith
  simp only [functionalB, hp0, ↓reduceIte] at hB_le
  -- Cancel `(vol (Λ K))^{1 - n}` on both sides!
  have hV_simp : (vol K / vol (Λ.op K)) ^ (n - 1) * (vol K) ^ (1 - (n : ℝ)) =
      (vol (Λ.op K)) ^ (1 - (n : ℝ)) := by
    have h1 : (vol K) ^ (1 - (n : ℝ)) = ((vol K) ^ (n - 1))⁻¹ := by
      rw [← Real.rpow_natCast (vol K) (n - 1), ← Real.rpow_neg hVK.le, Nat.cast_sub hn]
      push_cast; ring_nf
    have h2 : (vol (Λ.op K)) ^ (1 - (n : ℝ)) = ((vol (Λ.op K)) ^ (n - 1))⁻¹ := by
      rw [← Real.rpow_natCast (vol (Λ.op K)) (n - 1), ← Real.rpow_neg hVimg.le, Nat.cast_sub hn]
      push_cast; ring_nf
    rw [div_pow, h1, h2]
    field_simp [(pow_pos hVK (n - 1)).ne', (pow_pos hVimg (n - 1)).ne']
  rw [← mul_assoc, hV_simp] at hB_le
  have hOm_le : (functionalOmega p φ f_K) ^ ((n : ℝ) * (p - 1) / p) ≤
      (functionalOmega p φ (curvatureImageFn hn p φ K hK)) ^ ((n : ℝ) * (p - 1) / p) :=
    le_of_mul_le_mul_left hB_le (Real.rpow_pos_of_pos hVimg _)
  have hpow := Real.rpow_le_rpow
    (Real.rpow_nonneg (functionalOmega_pos hn p φ f_K).le _) hOm_le (inv_nonneg.mpr hn1_pos.le)
  rw [← Real.rpow_mul (functionalOmega_pos hn p φ f_K).le,
    ← Real.rpow_mul (functionalOmega_pos hn p φ _).le,
    show (n : ℝ) * (p - 1) / p * ((n : ℝ) - 1)⁻¹ = (n : ℝ) * (p - 1) / (p * ((n : ℝ) - 1)) by
      field_simp [hp0, hn1_pos.ne']] at hpow
  exact hpow

/-- **Lemma 3.5 (2) for `p = 0`**: `Ω_0^φ(K) ≤ Ω_0^φ(Λ_0^φ K)`. -/
theorem lemma_3_3_part2_zero {n : ℕ} (hn2 : 2 ≤ n) (ctx : MixedVolumeContext n)
    {φ : PosContSphere n}
    (Λ : CurvatureImageOp (Nat.lt_of_lt_of_le (by decide) hn2) ctx 0 φ)
    {K : ConvexBody (E n)} (hK : HasOriginInInterior K) (hc : SatisfiesCentroidCond 0 φ K)
    {f_K : PosContSphere n} (hfK : ctx.HasCurvatureFn K f_K) :
    functionalOmega 0 φ f_K ≤
      functionalOmega 0 φ (curvatureImageFn (Nat.lt_of_lt_of_le (by decide) hn2) 0 φ K hK) := by
  have hn : 0 < n := Nat.lt_of_lt_of_le (by decide) hn2
  have himg : HasOriginInInterior (Λ.op K) := Λ.op_hasOriginInInterior hK hc
  have hVK : 0 < vol K := vol_pos_of_hasOriginInInterior hK
  have hVimg : 0 < vol (Λ.op K) := vol_pos_of_hasOriginInInterior himg
  have hkid := key_identity hn (by norm_num : (0 : ℝ) ≠ 1) φ hK himg
  have hV1K : ∫ u : Sphere n, supportOnSphere (translate K (-0)) u * f_K u ∂(sphereMeasure n) =
      (n : ℝ) * vol K := ctx.integral_support_mul_curvatureFn hn (x := 0) hK hfK
  have hhold := holder_jensen_le hn zero_lt_one φ (x := 0) hK f_K hV1K
  rw [neg_zero, translate_zero] at hhold
  have hB_le : (vol K / vol (Λ.op K)) ^ (n - 1) * functionalB 0 φ K f_K ≤
      functionalB 0 φ (Λ.op K) (curvatureImageFn hn 0 φ K hK) := by
    rw [hkid]
    have hmul := mul_le_mul_of_nonneg_left hhold (pow_nonneg (div_nonneg hVK.le hVimg.le) (n - 1))
    linarith
  rw [functionalB_zero_eq_gamma_mul_omega hn φ K f_K,
    functionalB_zero_eq_gamma_mul_omega hn φ (Λ.op K) _] at hB_le
  have hV_simp : (vol K / vol (Λ.op K)) ^ (n - 1) * (vol K) ^ (1 - (n : ℝ)) =
      (vol (Λ.op K)) ^ (1 - (n : ℝ)) := by
    have h1 : (vol K) ^ (1 - (n : ℝ)) = ((vol K) ^ (n - 1))⁻¹ := by
      rw [← Real.rpow_natCast (vol K) (n - 1), ← Real.rpow_neg hVK.le, Nat.cast_sub hn]
      push_cast; ring_nf
    have h2 : (vol (Λ.op K)) ^ (1 - (n : ℝ)) = ((vol (Λ.op K)) ^ (n - 1))⁻¹ := by
      rw [← Real.rpow_natCast (vol (Λ.op K)) (n - 1), ← Real.rpow_neg hVimg.le, Nat.cast_sub hn]
      push_cast; ring_nf
    rw [div_pow, h1, h2]
    field_simp [(pow_pos hVK (n - 1)).ne', (pow_pos hVimg (n - 1)).ne']
  have hL : (vol K / vol (Λ.op K)) ^ (n - 1) * ((vol K) ^ (1 - (n : ℝ)) * zeroGamma φ *
      functionalOmega 0 φ f_K) =
      ((vol (Λ.op K)) ^ (1 - (n : ℝ)) * zeroGamma φ) * functionalOmega 0 φ f_K := by
    calc _ = ((vol K / vol (Λ.op K)) ^ (n - 1) * (vol K) ^ (1 - (n : ℝ))) *
              zeroGamma φ * functionalOmega 0 φ f_K := by ring
      _ = ((vol (Λ.op K)) ^ (1 - (n : ℝ)) * zeroGamma φ) * functionalOmega 0 φ f_K := by
          rw [hV_simp]
  rw [hL] at hB_le
  exact le_of_mul_le_mul_left hB_le (mul_pos (Real.rpow_pos_of_pos hVimg _) (zeroGamma_pos hn φ))

/-- External theorem [AGN, Theorem 9.2]: for `-n < p < 1` (and `p = -n` via Blaschke–Santaló),
every convex body `L ∈ 𝒦_o` admits a center `e_p ∈ int L` with `𝒜_p^1(L - e_p) ≤ 𝒜_p^1(B)`. -/
def AGNTheorem92 (n : ℕ) (p : ℝ) : Prop :=
  ∀ L : ConvexBody (E n), HasOriginInInterior L →
    ∃ e ∈ interior (L : Set (E n)),
      functionalA p (PosContSphere.one n) (translate L (-e)) ≤
        functionalA p (PosContSphere.one n) (unitBall n)

/-- Blaschke–Santaló inequality: every `L ∈ 𝒦_o` admits `s ∈ int L` (its Santaló point) with
`V(L) · V((L - s)°) ≤ V(B)²`. -/
def BlaschkeSantaloIneq (n : ℕ) : Prop :=
  ∀ L : ConvexBody (E n), HasOriginInInterior L →
    ∃ s : E n, ∃ hs : s ∈ interior (L : Set (E n)),
      vol L * vol (polarBody (translate L (-s)) (hasOriginInInterior_translate_neg hs)) ≤
        (vol (unitBall n)) ^ 2

/-- For `p = -n`, `AGNTheorem92 n (-n)` is directly implied by `BlaschkeSantaloIneq n`. -/
theorem agn_neg_n_of_blaschke_santalo {n : ℕ} (hn : 0 < n) (hBS : BlaschkeSantaloIneq n) :
    AGNTheorem92 n (-(n : ℝ)) := by
  intro L hL
  obtain ⟨s, hs, hle⟩ := hBS L hL
  refine ⟨s, hs, ?_⟩
  rw [functionalA_neg_n_one hn (hasOriginInInterior_translate_neg hs),
    functionalA_neg_n_one hn (hasOriginInInterior_unitBall n), vol_translate]
  have hpolB : polarBody (unitBall n) (hasOriginInInterior_unitBall n) = unitBall n := by
    ext y
    change y ∈ polarBody (unitBall n) (hasOriginInInterior_unitBall n) ↔ y ∈ unitBall n
    rw [mem_polarBody_iff_supportFn_le_one, supportFn_unitBall]
    change ‖y‖ ≤ 1 ↔ y ∈ Metric.closedBall (0 : E n) 1
    simp [Metric.mem_closedBall, dist_zero_right]
  rw [hpolB]
  calc (n : ℝ) * vol L * vol (polarBody (translate L (-s)) (hasOriginInInterior_translate_neg hs))
      = (n : ℝ) * (vol L * vol (polarBody (translate L (-s)) (hasOriginInInterior_translate_neg hs))) := by ring
    _ ≤ (n : ℝ) * (vol (unitBall n)) ^ 2 :=
        mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg n)
    _ = (n : ℝ) * vol (unitBall n) * vol (unitBall n) := by ring

/-- Uniform upper bound `ℬ_p^φ(L) ≤ c_{p,φ}` for all `L ∈ ℱ_o` when `p < 1, p ≠ 0`. -/
theorem functionalB_le_const_ne_zero {n : ℕ} (hn : 0 < n) (ctx : MixedVolumeContext n)
    {p : ℝ} (hp : p < 1) (hp0 : p ≠ 0) (φ : PosContSphere n)
    (hAGN : AGNTheorem92 n p) :
    ∃ c > 0, ∀ {L : ConvexBody (E n)}, HasOriginInInterior L →
      ∀ f_L : PosContSphere n, ctx.HasCurvatureFn L f_L → functionalB p φ L f_L ≤ c := by
  obtain ⟨C, hCpos, hCle⟩ := exists_const_functionalA_le_one hn hp0 φ
  let c : ℝ := (n : ℝ) ^ n * (C * functionalA p (PosContSphere.one n) (unitBall n))
  have hcpos : 0 < c :=
    mul_pos (pow_pos (Nat.cast_pos.mpr hn) n)
      (mul_pos hCpos (functionalA_pos hn p (PosContSphere.one n) (hasOriginInInterior_unitBall n)))
  refine ⟨c, hcpos, fun {L} hL f_L hfL => ?_⟩
  obtain ⟨e, he, he_le⟩ := hAGN L hL
  have hLe : HasOriginInInterior (translate L (-e)) := hasOriginInInterior_translate_neg he
  have hV1 := ctx.integral_support_mul_curvatureFn hn he hfL
  calc functionalB p φ L f_L
      ≤ (n : ℝ) ^ n * functionalA p φ (translate L (-e)) := holder_jensen_le hn hp φ he f_L hV1
    _ ≤ (n : ℝ) ^ n * (C * functionalA p (PosContSphere.one n) (translate L (-e))) :=
        mul_le_mul_of_nonneg_left (hCle hLe) (pow_nonneg (Nat.cast_nonneg n) n)
    _ ≤ (n : ℝ) ^ n * (C * functionalA p (PosContSphere.one n) (unitBall n)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he_le hCpos.le)
          (pow_nonneg (Nat.cast_nonneg n) n)

/-- **Lemma 3.5 (3) for `p < 1, p ≠ 0`**: uniform positive lower and upper volume bounds
`c_p^φ · Ω_p^φ(K)^{n(p-1)/(p(n-1))} ≤ V((Λ_p^φ)^i K) ≤ V(K)` for all `i : ℕ`. -/
theorem lemma_3_3_part3_ne_zero {n : ℕ} (hn2 : 2 ≤ n) (ctx : MixedVolumeContext n)
    {p : ℝ} (hp : p < 1) (hp0 : p ≠ 0) {φ : PosContSphere n}
    (Λ : CurvatureImageOp (Nat.lt_of_lt_of_le (by decide) hn2) ctx p φ)
    (hAGN : AGNTheorem92 n p) :
    ∃ c_p > 0, ∀ {K : ConvexBody (E n)}, HasOriginInInterior K →
      SatisfiesCentroidCond p φ K → ∀ {f_K : PosContSphere n},
      ctx.HasCurvatureFn K f_K →
      ∀ i : ℕ,
        c_p * (functionalOmega p φ f_K) ^ ((n : ℝ) * (p - 1) / (p * ((n : ℝ) - 1))) ≤
          vol (Λ.op^[i] K) ∧
        vol (Λ.op^[i] K) ≤ vol K := by
  have hn : 0 < n := Nat.lt_of_lt_of_le (by decide) hn2
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn2; linarith
  obtain ⟨C, hCpos, hBle⟩ := functionalB_le_const_ne_zero hn ctx hp hp0 φ hAGN
  let c_p : ℝ := C ^ (-((n : ℝ) - 1)⁻¹)
  have hcp_pos : 0 < c_p := Real.rpow_pos_of_pos hCpos _
  refine ⟨c_p, hcp_pos, fun {K} hK hc {f_K} hfK i => ?_⟩
  -- For every `i`, `Λ^i K` has a curvature function `f_i` whose `Ω_p^φ` power is ≥ that of `f_K`.
  have hex : ∀ j : ℕ, ∃ f_j : PosContSphere n,
      ctx.HasCurvatureFn (Λ.op^[j] K) f_j ∧
      (functionalOmega p φ f_K) ^ ((n : ℝ) * (p - 1) / (p * ((n : ℝ) - 1))) ≤
        (functionalOmega p φ f_j) ^ ((n : ℝ) * (p - 1) / (p * ((n : ℝ) - 1))) := by
    intro j
    induction j with
    | zero => exact ⟨f_K, hfK, le_rfl⟩
    | succ k ih =>
      obtain ⟨f_k, hfk, hle_k⟩ := ih
      have hk := iterate_hasOriginInInterior Λ hK hc k
      rw [Function.iterate_succ_apply']
      refine ⟨curvatureImageFn hn p φ (Λ.op^[k] K) hk.1, Λ.op_hasCurvatureFn hk.1 hk.2, ?_⟩
      exact hle_k.trans (lemma_3_3_part2_ne_zero hn2 ctx hp hp0 Λ hk.1 hk.2 hfk)
  obtain ⟨f_i, hfi, hOm_ge⟩ := hex i
  have hi := iterate_hasOriginInInterior Λ hK hc i
  have hVi : 0 < vol (Λ.op^[i] K) := vol_pos_of_hasOriginInInterior hi.1
  have hBi : functionalB p φ (Λ.op^[i] K) f_i ≤ C := hBle hi.1 f_i hfi
  simp only [functionalB, hp0, ↓reduceIte] at hBi
  have hmul := mul_le_mul_of_nonneg_left hBi (Real.rpow_nonneg hVi.le ((n : ℝ) - 1))
  have hcancel : (vol (Λ.op^[i] K)) ^ ((n : ℝ) - 1) * (vol (Λ.op^[i] K)) ^ (1 - (n : ℝ)) = 1 := by
    rw [← Real.rpow_add hVi]; ring_nf; exact Real.rpow_zero _
  have hOm_le_CV : (functionalOmega p φ f_i) ^ ((n : ℝ) * (p - 1) / p) ≤
      C * (vol (Λ.op^[i] K)) ^ ((n : ℝ) - 1) := by
    calc (functionalOmega p φ f_i) ^ ((n : ℝ) * (p - 1) / p)
        = ((vol (Λ.op^[i] K)) ^ ((n : ℝ) - 1) * (vol (Λ.op^[i] K)) ^ (1 - (n : ℝ))) *
            (functionalOmega p φ f_i) ^ ((n : ℝ) * (p - 1) / p) := by rw [hcancel, one_mul]
      _ = (vol (Λ.op^[i] K)) ^ ((n : ℝ) - 1) *
            ((vol (Λ.op^[i] K)) ^ (1 - (n : ℝ)) * (functionalOmega p φ f_i) ^ ((n : ℝ) * (p - 1) / p)) := by ring
      _ ≤ (vol (Λ.op^[i] K)) ^ ((n : ℝ) - 1) * C := hmul
      _ = C * (vol (Λ.op^[i] K)) ^ ((n : ℝ) - 1) := by ring
  have hpow := Real.rpow_le_rpow
    (Real.rpow_nonneg (functionalOmega_pos hn p φ f_i).le _) hOm_le_CV (inv_nonneg.mpr hn1_pos.le)
  rw [← Real.rpow_mul (functionalOmega_pos hn p φ f_i).le,
    show (n : ℝ) * (p - 1) / p * ((n : ℝ) - 1)⁻¹ = (n : ℝ) * (p - 1) / (p * ((n : ℝ) - 1)) by
      field_simp [hp0, hn1_pos.ne'],
    Real.mul_rpow hCpos.le (Real.rpow_nonneg hVi.le _),
    ← Real.rpow_mul hVi.le, mul_inv_cancel₀ hn1_pos.ne', Real.rpow_one] at hpow
  have hlow : c_p * (functionalOmega p φ f_i) ^ ((n : ℝ) * (p - 1) / (p * ((n : ℝ) - 1))) ≤
      vol (Λ.op^[i] K) := by
    have hm := mul_le_mul_of_nonneg_left hpow hcp_pos.le
    have hCc : c_p * C ^ ((n : ℝ) - 1)⁻¹ = 1 := by
      simp only [c_p]; rw [← Real.rpow_add hCpos, neg_add_cancel, Real.rpow_zero]
    calc c_p * (functionalOmega p φ f_i) ^ ((n : ℝ) * (p - 1) / (p * ((n : ℝ) - 1)))
        ≤ c_p * (C ^ ((n : ℝ) - 1)⁻¹ * vol (Λ.op^[i] K)) := hm
      _ = (c_p * C ^ ((n : ℝ) - 1)⁻¹) * vol (Λ.op^[i] K) := by ring
      _ = vol (Λ.op^[i] K) := by rw [hCc, one_mul]
  exact ⟨(mul_le_mul_of_nonneg_left hOm_ge hcp_pos.le).trans hlow,
    vol_iterate_le_initial hn2 ctx Λ hK hc i⟩

/-- **Lemma 3.5 (3) for `p = 0`**: uniform positive lower and upper volume bounds
`c_0^φ · Ω_0^φ(K)^{1/(n-1)} ≤ V((Λ_0^φ)^i K) ≤ V(K)` for all `i : ℕ`. -/
theorem lemma_3_3_part3_zero {n : ℕ} (hn2 : 2 ≤ n) (ctx : MixedVolumeContext n)
    {φ : PosContSphere n}
    (Λ : CurvatureImageOp (Nat.lt_of_lt_of_le (by decide) hn2) ctx 0 φ)
    (hBS : BlaschkeSantaloIneq n) :
    ∃ c_0 > 0, ∀ {K : ConvexBody (E n)}, HasOriginInInterior K →
      SatisfiesCentroidCond 0 φ K → ∀ {f_K : PosContSphere n},
      ctx.HasCurvatureFn K f_K →
      ∀ i : ℕ,
        c_0 * (functionalOmega 0 φ f_K) ^ (1 / ((n : ℝ) - 1)) ≤ vol (Λ.op^[i] K) ∧
        vol (Λ.op^[i] K) ≤ vol K := by
  have hn : 0 < n := Nat.lt_of_lt_of_le (by decide) hn2
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn2; linarith
  obtain ⟨c_φ, hcφ_pos, hB0⟩ := functionalB_zero_le_of_blaschke_santalo hn φ
  have hγ_pos : 0 < zeroGamma φ := zeroGamma_pos hn φ
  let c_0 : ℝ := (zeroGamma φ / c_φ) ^ (1 / ((n : ℝ) - 1))
  have hc0_pos : 0 < c_0 := Real.rpow_pos_of_pos (div_pos hγ_pos hcφ_pos) _
  refine ⟨c_0, hc0_pos, fun {K} hK hc {f_K} hfK i => ?_⟩
  have hex : ∀ j : ℕ, ∃ f_j : PosContSphere n,
      ctx.HasCurvatureFn (Λ.op^[j] K) f_j ∧
      functionalOmega 0 φ f_K ≤ functionalOmega 0 φ f_j := by
    intro j
    induction j with
    | zero => exact ⟨f_K, hfK, le_rfl⟩
    | succ k ih =>
      obtain ⟨f_k, hfk, hle_k⟩ := ih
      have hk := iterate_hasOriginInInterior Λ hK hc k
      rw [Function.iterate_succ_apply']
      refine ⟨curvatureImageFn hn 0 φ (Λ.op^[k] K) hk.1, Λ.op_hasCurvatureFn hk.1 hk.2, ?_⟩
      exact hle_k.trans (lemma_3_3_part2_zero hn2 ctx Λ hk.1 hk.2 hfk)
  obtain ⟨f_i, hfi, hOm_ge⟩ := hex i
  have hi := iterate_hasOriginInInterior Λ hK hc i
  have hVi : 0 < vol (Λ.op^[i] K) := vol_pos_of_hasOriginInInterior hi.1
  obtain ⟨s, hs, hBS_i⟩ := hBS (Λ.op^[i] K) hi.1
  have hV1_i := ctx.integral_support_mul_curvatureFn hn hs hfi
  have hBi : functionalB 0 φ (Λ.op^[i] K) f_i ≤ c_φ := hB0 hs f_i hV1_i hBS_i
  rw [functionalB_zero_eq_gamma_mul_omega hn φ (Λ.op^[i] K) f_i] at hBi
  have hcancel : (vol (Λ.op^[i] K)) ^ ((n : ℝ) - 1) * (vol (Λ.op^[i] K)) ^ (1 - (n : ℝ)) = 1 := by
    rw [← Real.rpow_add hVi]; ring_nf; exact Real.rpow_zero _
  have hmul := mul_le_mul_of_nonneg_left hBi (Real.rpow_nonneg hVi.le ((n : ℝ) - 1))
  have hOm_le : (zeroGamma φ / c_φ) * functionalOmega 0 φ f_i ≤
      (vol (Λ.op^[i] K)) ^ ((n : ℝ) - 1) := by
    have h1 : zeroGamma φ * functionalOmega 0 φ f_i ≤ c_φ * (vol (Λ.op^[i] K)) ^ ((n : ℝ) - 1) := by
      calc zeroGamma φ * functionalOmega 0 φ f_i
          = ((vol (Λ.op^[i] K)) ^ ((n : ℝ) - 1) * (vol (Λ.op^[i] K)) ^ (1 - (n : ℝ))) *
              (zeroGamma φ * functionalOmega 0 φ f_i) := by rw [hcancel, one_mul]
        _ = (vol (Λ.op^[i] K)) ^ ((n : ℝ) - 1) *
              ((vol (Λ.op^[i] K)) ^ (1 - (n : ℝ)) * zeroGamma φ * functionalOmega 0 φ f_i) := by ring
        _ ≤ (vol (Λ.op^[i] K)) ^ ((n : ℝ) - 1) * c_φ := hmul
        _ = c_φ * (vol (Λ.op^[i] K)) ^ ((n : ℝ) - 1) := by ring
    rw [div_mul_eq_mul_div, div_le_iff₀ hcφ_pos]
    linarith
  have hpow := Real.rpow_le_rpow
    (mul_nonneg (div_nonneg hγ_pos.le hcφ_pos.le) (functionalOmega_pos hn 0 φ f_i).le)
    hOm_le (div_nonneg zero_le_one hn1_pos.le)
  rw [Real.mul_rpow (div_nonneg hγ_pos.le hcφ_pos.le) (functionalOmega_pos hn 0 φ f_i).le,
    ← Real.rpow_mul hVi.le, mul_one_div_cancel hn1_pos.ne', Real.rpow_one] at hpow
  have hOm_pow := Real.rpow_le_rpow (functionalOmega_pos hn 0 φ f_K).le hOm_ge
    (div_nonneg zero_le_one hn1_pos.le)
  exact ⟨(mul_le_mul_of_nonneg_left hOm_pow hc0_pos.le).trans hpow,
    vol_iterate_le_initial hn2 ctx Λ hK hc i⟩

/-- Corollary of Lemma 3.5 (3) for ANY `K ∈ 𝒦_o` (without assuming `K ∈ ℱ`):
by shifting one step to `K₁ = Λ_p^φ K ∈ ℱ_o`, there exists a uniform lower bound `v₀ > 0`
such that `v₀ ≤ V((Λ_p^φ)^i K) ≤ V(K)` for every `i : ℕ`. -/
theorem uniform_volume_bounds_general {n : ℕ} (hn2 : 2 ≤ n) (ctx : MixedVolumeContext n)
    {p : ℝ} (hp : p < 1) {φ : PosContSphere n}
    (Λ : CurvatureImageOp (Nat.lt_of_lt_of_le (by decide) hn2) ctx p φ)
    (hBound : if p = 0 then BlaschkeSantaloIneq n else AGNTheorem92 n p)
    {K : ConvexBody (E n)} (hK : HasOriginInInterior K) (hc : SatisfiesCentroidCond p φ K) :
    ∃ v₀ > 0, ∀ i : ℕ, v₀ ≤ vol (Λ.op^[i] K) ∧ vol (Λ.op^[i] K) ≤ vol K := by
  have hn : 0 < n := Nat.lt_of_lt_of_le (by decide) hn2
  have hK1 : HasOriginInInterior (Λ.op K) := Λ.op_hasOriginInInterior hK hc
  have hc1 : SatisfiesCentroidCond p φ (Λ.op K) := Λ.op_centroid hK hc
  have hf1 : ctx.HasCurvatureFn (Λ.op K) (curvatureImageFn hn p φ K hK) :=
    Λ.op_hasCurvatureFn hK hc
  by_cases hp0 : p = 0
  · subst hp0
    simp only [↓reduceIte] at hBound
    obtain ⟨c₀, hc0_pos, hlem⟩ := lemma_3_3_part3_zero hn2 ctx Λ hBound
    let v₁ : ℝ := c₀ * (functionalOmega 0 φ (curvatureImageFn hn 0 φ K hK)) ^ (1 / ((n : ℝ) - 1))
    have hv1_pos : 0 < v₁ := mul_pos hc0_pos (Real.rpow_pos_of_pos (functionalOmega_pos hn 0 φ _) _)
    refine ⟨min (vol K) v₁, lt_min (vol_pos_of_hasOriginInInterior hK) hv1_pos, fun i => ?_⟩
    refine ⟨?_, vol_iterate_le_initial hn2 ctx Λ hK hc i⟩
    cases i with
    | zero => simp
    | succ k =>
      rw [Function.iterate_succ_apply]
      exact (min_le_right _ _).trans (hlem hK1 hc1 hf1 k).1
  · simp only [hp0, ↓reduceIte] at hBound
    obtain ⟨c_p, hcp_pos, hlem⟩ := lemma_3_3_part3_ne_zero hn2 ctx hp hp0 Λ hBound
    let v₁ : ℝ := c_p * (functionalOmega p φ (curvatureImageFn hn p φ K hK)) ^
      ((n : ℝ) * (p - 1) / (p * ((n : ℝ) - 1)))
    have hv1_pos : 0 < v₁ := mul_pos hcp_pos (Real.rpow_pos_of_pos (functionalOmega_pos hn p φ _) _)
    refine ⟨min (vol K) v₁, lt_min (vol_pos_of_hasOriginInInterior hK) hv1_pos, fun i => ?_⟩
    refine ⟨?_, vol_iterate_le_initial hn2 ctx Λ hK hc i⟩
    cases i with
    | zero => simp
    | succ k =>
      rw [Function.iterate_succ_apply]
      exact (min_le_right _ _).trans (hlem hK1 hc1 hf1 k).1

/-! ### Introduction `p = -n, φ ≡ 1` affine curvature image estimates (lines 84–98) -/

/-- **Affine isoperimetric inequality** (line 90):
`Ω(L)^{n+1} ≤ n^{n+1} V(B)^2 V(L)^{n-1}`, derived from Eq. (3.5) and Blaschke–Santaló. -/
theorem affine_isoperimetric_ineq {n : ℕ} (hn2 : 2 ≤ n) (ctx : MixedVolumeContext n)
    (hBS : BlaschkeSantaloIneq n)
    {L : ConvexBody (E n)} (hL : HasOriginInInterior L)
    {f_L : PosContSphere n} (hfL : ctx.HasCurvatureFn L f_L) :
    (affineSurfaceArea f_L) ^ (n + 1) ≤
      (n : ℝ) ^ (n + 1) * (vol (unitBall n)) ^ 2 * (vol L) ^ (n - 1) := by
  have hn : 0 < n := Nat.lt_of_lt_of_le (by decide) hn2
  have hp : -(n : ℝ) < 1 := by
    have : (0 : ℝ) < n := Nat.cast_pos.mpr hn; linarith
  obtain ⟨s, hs, hBS_L⟩ := hBS L hL
  have hLs := hasOriginInInterior_translate_neg hs
  have hV1 := ctx.integral_support_mul_curvatureFn hn hs hfL
  have hhold := holder_jensen_le hn hp (PosContSphere.one n) hs f_L hV1
  rw [functionalB_neg_n_one hn L f_L, functionalA_neg_n_one hn hLs, vol_translate] at hhold
  have hVL : 0 < vol L := vol_pos_of_hasOriginInInterior hL
  have hcancel : (vol L) ^ (n - 1) * (vol L) ^ (1 - (n : ℝ)) = 1 := by
    rw [← Real.rpow_natCast (vol L) (n - 1), ← Real.rpow_add hVL, Nat.cast_sub hn]
    push_cast; ring_nf; exact Real.rpow_zero _
  have hmul := mul_le_mul_of_nonneg_left hhold (pow_nonneg hVL.le (n - 1))
  have hnn : (n : ℝ) ^ n * (n : ℝ) = (n : ℝ) ^ (n + 1) := by rw [pow_succ]
  calc (affineSurfaceArea f_L) ^ (n + 1)
      = ((vol L) ^ (n - 1) * (vol L) ^ (1 - (n : ℝ))) * (affineSurfaceArea f_L) ^ (n + 1) := by
        rw [hcancel, one_mul]
    _ = (vol L) ^ (n - 1) * ((vol L) ^ (1 - (n : ℝ)) * (affineSurfaceArea f_L) ^ (n + 1)) := by ring
    _ ≤ (vol L) ^ (n - 1) * ((n : ℝ) ^ n * ((n : ℝ) * vol L *
          vol (polarBody (translate L (-s)) hLs))) := hmul
    _ = (n : ℝ) ^ (n + 1) * (vol L * vol (polarBody (translate L (-s)) hLs)) *
          (vol L) ^ (n - 1) := by rw [← hnn]; ring
    _ ≤ (n : ℝ) ^ (n + 1) * (vol (unitBall n)) ^ 2 * (vol L) ^ (n - 1) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hBS_L (pow_nonneg (Nat.cast_nonneg n) (n + 1)))
          (pow_nonneg hVL.le (n - 1))

/-- Introduction inequality (line 85): `Ω(K) ≤ Ω(Λ K)`. -/
theorem affineSurfaceArea_le_image {n : ℕ} (hn2 : 2 ≤ n) (ctx : MixedVolumeContext n)
    (Λ : CurvatureImageOp (Nat.lt_of_lt_of_le (by decide) hn2) ctx (-(n : ℝ)) (PosContSphere.one n))
    {K : ConvexBody (E n)} (hK : HasOriginInInterior K)
    (hc : SatisfiesCentroidCond (-(n : ℝ)) (PosContSphere.one n) K)
    {f_K : PosContSphere n} (hfK : ctx.HasCurvatureFn K f_K) :
    affineSurfaceArea f_K ≤
      affineSurfaceArea (curvatureImageFn (Nat.lt_of_lt_of_le (by decide) hn2)
        (-(n : ℝ)) (PosContSphere.one n) K hK) := by
  have hn : 0 < n := Nat.lt_of_lt_of_le (by decide) hn2
  have himg := Λ.op_hasOriginInInterior hK hc
  have hV1 : ∫ u : Sphere n, supportOnSphere K u * f_K u ∂(sphereMeasure n) = (n : ℝ) * vol K := by
    have := ctx.integral_support_mul_curvatureFn hn (x := 0) hK hfK
    simpa using this
  have h1 := affineSurfaceArea_pow_le hn hK f_K hV1
  have h2 := affineSurfaceArea_image_pow hn hK himg
  have hpow : (affineSurfaceArea f_K) ^ (n + 1) ≤
      (affineSurfaceArea (curvatureImageFn hn (-(n : ℝ)) (PosContSphere.one n) K hK)) ^ (n + 1) := by
    linarith
  exact le_of_pow_le_pow_left₀ (Nat.succ_ne_zero n)
    (functionalOmega_pos hn (-(n : ℝ)) (PosContSphere.one n) _).le hpow

/-- Introduction inequality (line 86 & line 96): volume product monotonicity along `Λ^i K`:
`V(Λ^i K) V((Λ^i K)°) ≤ (V(Λ^{i+1} K) / V(Λ^i K))^{n-1} V(Λ^{i+1} K) V((Λ^{i+1} K)°)`. -/
theorem volume_product_iterate_step {n : ℕ} (hn2 : 2 ≤ n) (ctx : MixedVolumeContext n)
    (Λ : CurvatureImageOp (Nat.lt_of_lt_of_le (by decide) hn2) ctx (-(n : ℝ)) (PosContSphere.one n))
    {K : ConvexBody (E n)} (hK : HasOriginInInterior K)
    (hc : SatisfiesCentroidCond (-(n : ℝ)) (PosContSphere.one n) K) (i : ℕ) :
    let hi := (iterate_hasOriginInInterior Λ hK hc i).1
    let hi1 := (iterate_hasOriginInInterior Λ hK hc (i + 1)).1
    vol (Λ.op^[i] K) * vol (polarBody (Λ.op^[i] K) hi) ≤
      (vol (Λ.op^[i + 1] K) / vol (Λ.op^[i] K)) ^ (n - 1) *
        (vol (Λ.op^[i + 1] K) * vol (polarBody (Λ.op^[i + 1] K) hi1)) := by
  intro hi hi1
  have hn : 0 < n := Nat.lt_of_lt_of_le (by decide) hn2
  have hp : -(n : ℝ) < 1 := by
    have : (0 : ℝ) < n := Nat.cast_pos.mpr hn; linarith
  have hic := (iterate_hasOriginInInterior Λ hK hc i).2
  have hlem := (lemma_3_3_part1 hn2 ctx hp Λ hi hic).1
  rw [functionalA_neg_n_one hn hi,
    show Λ.op (Λ.op^[i] K) = Λ.op^[i + 1] K from (Function.iterate_succ_apply' Λ.op i K).symm,
    functionalA_neg_n_one hn hi1] at hlem
  have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hrew1 : (n : ℝ) * vol (Λ.op^[i] K) * vol (polarBody (Λ.op^[i] K) hi) =
      (n : ℝ) * (vol (Λ.op^[i] K) * vol (polarBody (Λ.op^[i] K) hi)) := by ring
  have hrew2 : (vol (Λ.op^[i + 1] K) / vol (Λ.op^[i] K)) ^ (n - 1) *
      ((n : ℝ) * vol (Λ.op^[i + 1] K) * vol (polarBody (Λ.op^[i + 1] K) hi1)) =
      (n : ℝ) * ((vol (Λ.op^[i + 1] K) / vol (Λ.op^[i] K)) ^ (n - 1) *
        (vol (Λ.op^[i + 1] K) * vol (polarBody (Λ.op^[i + 1] K) hi1))) := by ring
  rw [hrew1, hrew2] at hlem
  exact le_of_mul_le_mul_left hlem hn0

/-- Introduction inequality (line 97): inductive volume bounds along `Λ^i K` for `K ∈ ℱ_o`:
`(Ω(K)^{n+1} / (n^{n+1} V(B)^2))^{1/(n-1)} ≤ V(Λ^i K) ≤ V(K)`. -/
theorem affine_iterate_volume_bounds {n : ℕ} (hn2 : 2 ≤ n) (ctx : MixedVolumeContext n)
    (Λ : CurvatureImageOp (Nat.lt_of_lt_of_le (by decide) hn2) ctx (-(n : ℝ)) (PosContSphere.one n))
    (hBS : BlaschkeSantaloIneq n)
    {K : ConvexBody (E n)} (hK : HasOriginInInterior K)
    (hc : SatisfiesCentroidCond (-(n : ℝ)) (PosContSphere.one n) K)
    {f_K : PosContSphere n} (hfK : ctx.HasCurvatureFn K f_K) (i : ℕ) :
    ((affineSurfaceArea f_K) ^ (n + 1) / ((n : ℝ) ^ (n + 1) * (vol (unitBall n)) ^ 2)) ^
        (1 / ((n : ℝ) - 1)) ≤ vol (Λ.op^[i] K) ∧
    vol (Λ.op^[i] K) ≤ vol K := by
  have hn : 0 < n := Nat.lt_of_lt_of_le (by decide) hn2
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn2; linarith
  have hex : ∀ j : ℕ, ∃ f_j : PosContSphere n,
      ctx.HasCurvatureFn (Λ.op^[j] K) f_j ∧ affineSurfaceArea f_K ≤ affineSurfaceArea f_j := by
    intro j
    induction j with
    | zero => exact ⟨f_K, hfK, le_rfl⟩
    | succ k ih =>
      obtain ⟨f_k, hfk, hle_k⟩ := ih
      have hk := iterate_hasOriginInInterior Λ hK hc k
      rw [Function.iterate_succ_apply']
      refine ⟨curvatureImageFn hn (-(n : ℝ)) (PosContSphere.one n) (Λ.op^[k] K) hk.1,
        Λ.op_hasCurvatureFn hk.1 hk.2, ?_⟩
      exact hle_k.trans (affineSurfaceArea_le_image hn2 ctx Λ hk.1 hk.2 hfk)
  obtain ⟨f_i, hfi, hOm_ge⟩ := hex i
  have hi := iterate_hasOriginInInterior Λ hK hc i
  have hVi : 0 < vol (Λ.op^[i] K) := vol_pos_of_hasOriginInInterior hi.1
  have hisop := affine_isoperimetric_ineq hn2 ctx hBS hi.1 hfi
  have hden_pos : 0 < (n : ℝ) ^ (n + 1) * (vol (unitBall n)) ^ 2 :=
    mul_pos (pow_pos (Nat.cast_pos.mpr hn) (n + 1)) (pow_pos (vol_unitBall_pos n) 2)
  have hpow_ge : (affineSurfaceArea f_K) ^ (n + 1) ≤ (affineSurfaceArea f_i) ^ (n + 1) :=
    pow_le_pow_left₀ (functionalOmega_pos hn _ _ _).le hOm_ge (n + 1)
  have hdiv : (affineSurfaceArea f_K) ^ (n + 1) / ((n : ℝ) ^ (n + 1) * (vol (unitBall n)) ^ 2) ≤
      (vol (Λ.op^[i] K)) ^ (n - 1) := by
    rw [div_le_iff₀ hden_pos]
    linarith
  have hroot := Real.rpow_le_rpow
    (div_nonneg (pow_nonneg (functionalOmega_pos hn _ _ _).le _) hden_pos.le)
    hdiv (div_nonneg zero_le_one hn1_pos.le)
  have hVroot : ((vol (Λ.op^[i] K)) ^ (n - 1)) ^ (1 / ((n : ℝ) - 1)) = vol (Λ.op^[i] K) := by
    rw [← Real.rpow_natCast (vol (Λ.op^[i] K)) (n - 1), ← Real.rpow_mul hVi.le,
      Nat.cast_sub hn]
    push_cast
    rw [mul_one_div_cancel hn1_pos.ne', Real.rpow_one]
  rw [hVroot] at hroot
  exact ⟨hroot, vol_iterate_le_initial hn2 ctx Λ hK hc i⟩

end

end CurvatureImageIterations
