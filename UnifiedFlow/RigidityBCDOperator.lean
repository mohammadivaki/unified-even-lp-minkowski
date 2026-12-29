/-
Adapted from M. N. Ivaki's Lean formalization of Iterations of curvature images,
PDE/BCDOperator.lean.
https://github.com/mohammadivaki/curvature-image-iterations/tree/227beb432bfb0c299e064e6afa2874f45d234097/CurvatureImageIterations
-/
module

public import UnifiedFlow.RigidityBCDChart
public import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
public import TauCeti.Analysis.Calculus.Morse.Linearization
public import TauCeti.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Connected
public import UnifiedFlow.Vendor.TauCeti.Analysis.PDE.MaximumPrinciple.HopfLemma

/-! # The elliptic operator of Brendle, Choi and Daskalopoulos

The pseudoinverse inverts the tangential Hessian on the tangent space
and vanishes in the normal direction. The strong maximum principle
applies in a gnomonic chart. -/

@[expose] public section
noncomputable section

open scoped RealInnerProductSpace Pointwise Topology NNReal ContDiff Gradient Matrix Classical
open Set Metric Filter InnerProductSpace

namespace UnifiedFlow.Rigidity.BCD

set_option maxSynthPendingDepth 3

/-! ### Section 1: Tangential Hessian Pseudoinverse `B_x = (D² h(x) + P_x)⁻¹ - P_x` -/

section PseudoInv

variable {m : ℕ}

private lemma basisFun_toBasis_apply {k : ℕ} (i : Fin k) :
    (EuclideanSpace.basisFun (Fin k) ℝ).toBasis i = EuclideanSpace.single i (1 : ℝ) := by
  rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]

private lemma basisFun_repr_apply {k : ℕ} (v : E k) (i : Fin k) :
    (EuclideanSpace.basisFun (Fin k) ℝ).toBasis.repr v i = v i := by
  rw [OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]

lemma ofLp_sum_apply {ι : Type*} {k : ℕ} (s : Finset ι) (f : ι → E k) (j : Fin k) :
    (∑ x ∈ s, f x) j = ∑ x ∈ s, f x j := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma continuous_finset_sum' {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [AddCommMonoid Y] [ContinuousAdd Y] (s : Finset ι) (f : ι → X → Y)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma toLin_basisFun_apply {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) (v : E k) (i : Fin k) :
    (Matrix.toLin (EuclideanSpace.basisFun (Fin k) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin k) ℝ).toBasis M v) i = ∑ j : Fin k, M i j * v j := by
  rw [Matrix.toLin_apply, ofLp_sum_apply]
  have h1 : ∀ x : Fin k, (M *ᵥ (EuclideanSpace.basisFun (Fin k) ℝ).toBasis.repr v) x =
      ∑ j : Fin k, M x j * v j := fun x => by
    rw [Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun j _ => by rw [basisFun_repr_apply]
  have hsingle : ∀ x : Fin k, (EuclideanSpace.single x (1 : ℝ)) i = if i = x then 1 else 0 := fun x => by
    simp
  simp only [PiLp.smul_apply, smul_eq_mul, basisFun_toBasis_apply, h1, hsingle, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

lemma clm_add_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f g : E →L[ℝ] F) (x : E) :
    (f + g) x = f x + g x := rfl

lemma clm_sub_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f g : E →L[ℝ] F) (x : E) :
    (f - g) x = f x - g x := rfl

lemma clm_smul_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (c : ℝ) (f : E →L[ℝ] F) (x : E) :
    (c • f) x = c • f x := rfl

lemma clm_zero_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (x : E) :
    (0 : E →L[ℝ] F) x = 0 := rfl

private lemma toMatrix_basisFun_apply {k : ℕ} (T : E k →ₗ[ℝ] E k) (i j : Fin k) :
    LinearMap.toMatrix (EuclideanSpace.basisFun (Fin k) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin k) ℝ).toBasis T i j = (T (EuclideanSpace.single j (1 : ℝ))) i := by
  rw [LinearMap.toMatrix_apply, basisFun_toBasis_apply, basisFun_repr_apply]

/-- Matrix of `D² h(x) + P_x` in the standard basis of `E (m + 1)`, where `P_x v = ‖x‖⁻² ⟪x, v⟫ x`. -/
def bcdRegMat (h : E (m + 1) → ℝ) (x : E (m + 1)) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  let b0 := EuclideanSpace.basisFun (Fin (m + 1)) ℝ
  LinearMap.toMatrix b0.toBasis b0.toBasis (fderiv ℝ (∇ h) x).toLinearMap +
    Matrix.of fun i j => (x i * x j) / ‖x‖ ^ 2

/-- Matrix of the tangential Hessian pseudoinverse `B_x = (D² h(x) + P_x)⁻¹ - P_x`. -/
def bcdPseudoInvMat (h : E (m + 1) → ℝ) (x : E (m + 1)) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  (bcdRegMat h x)⁻¹ - Matrix.of fun i j => (x i * x j) / ‖x‖ ^ 2

/-- Tangential Hessian pseudoinverse `B_x : E (m + 1) →ₗ[ℝ] E (m + 1)`. -/
def bcdPseudoInv (h : E (m + 1) → ℝ) (x : E (m + 1)) : E (m + 1) →ₗ[ℝ] E (m + 1) :=
  let b0 := EuclideanSpace.basisFun (Fin (m + 1)) ℝ
  Matrix.toLin b0.toBasis b0.toBasis (bcdPseudoInvMat h x)

private lemma regLin_apply (h : E (m + 1) → ℝ) (x v : E (m + 1)) :
    let b0 := EuclideanSpace.basisFun (Fin (m + 1)) ℝ
    Matrix.toLin b0.toBasis b0.toBasis (bcdRegMat h x) v =
      fderiv ℝ (∇ h) x v + (⟪x, v⟫ / ‖x‖ ^ 2) • x := by
  intro b0
  rw [bcdRegMat, map_add, LinearMap.add_apply, Matrix.toLin_toMatrix]
  congr 1
  ext i
  rw [toLin_basisFun_apply, PiLp.smul_apply, smul_eq_mul,
    PiLp.inner_apply, Finset.sum_div, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  change (x i * x j / ‖x‖ ^ 2) * v j = v j * x j / ‖x‖ ^ 2 * x i
  ring

private lemma projLin_apply (x v : E (m + 1)) :
    let b0 := EuclideanSpace.basisFun (Fin (m + 1)) ℝ
    Matrix.toLin b0.toBasis b0.toBasis (Matrix.of fun i j => (x i * x j) / ‖x‖ ^ 2) v =
      (⟪x, v⟫ / ‖x‖ ^ 2) • x := by
  intro b0
  ext i
  rw [toLin_basisFun_apply, PiLp.smul_apply, smul_eq_mul,
    PiLp.inner_apply, Finset.sum_div, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  change (x i * x j / ‖x‖ ^ 2) * v j = v j * x j / ‖x‖ ^ 2 * x i
  ring

lemma bcdRegMat_isHermitian {L : ConvexBody (E (m + 1))} (hL : L.IsC2Plus)
    {x : E (m + 1)} (hx : x ≠ 0) : (bcdRegMat L.innerSupportFun x).IsHermitian := by
  have hsymm := ConvexBody.inner_fderiv_gradient_symm (ConvexBody.isC2Plus_iff.mp hL).1 hx
  ext i j
  simp only [bcdRegMat, Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.of_apply, star_trivial,
    toMatrix_basisFun_apply, ContinuousLinearMap.coe_coe]
  have h1 : ∀ a b : Fin (m + 1),
      (fderiv ℝ (∇ L.innerSupportFun) x (EuclideanSpace.single b 1)) a =
        ⟪EuclideanSpace.single a 1, fderiv ℝ (∇ L.innerSupportFun) x (EuclideanSpace.single b 1)⟫ := fun a b => by
    rw [EuclideanSpace.inner_single_left]; simp
  rw [h1 j i, h1 i j, ← hsymm, real_inner_comm]
  ring

lemma bcdRegMat_quad_pos {L : ConvexBody (E (m + 1))} (hL : L.IsC2Plus)
    {x : E (m + 1)} (hx : x ≠ 0) {v : E (m + 1)} (hv : v ≠ 0) :
    0 < ⟪Matrix.toLin (EuclideanSpace.basisFun (Fin (m + 1)) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin (m + 1)) ℝ).toBasis (bcdRegMat L.innerSupportFun x) v, v⟫ := by
  rw [regLin_apply, inner_add_left, real_inner_smul_left]
  have hh_hom : ∀ z (t : ℝ), 0 ≤ t → L.innerSupportFun (t • z) = t * L.innerSupportFun z :=
    fun z _ ht => L.innerSupportFun_smul_of_nonneg z ht
  have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let u : Sphere (m + 1) := ⟨‖x‖⁻¹ • x, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxn.le),
      inv_mul_cancel₀ hxn.ne']⟩
  have hx_eq : x = ‖x‖ • u.1 := by
    dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hxn.ne', one_smul]
  let v_perp : E (m + 1) := v - (⟪x, v⟫ / ‖x‖ ^ 2) • x
  have hv_perp_orth : v_perp ∈ (ℝ ∙ u.1)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    dsimp only [v_perp, u]
    rw [real_inner_smul_left, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ (pow_ne_zero 2 hxn.ne'), sub_self, mul_zero]
  have hkill : fderiv ℝ (∇ L.innerSupportFun) x x = 0 :=
    ConvexBody.fderiv_gradient_self (ConvexBody.isC2Plus_iff.mp hL).1 hh_hom hx
  have hsymm := ConvexBody.inner_fderiv_gradient_symm (ConvexBody.isC2Plus_iff.mp hL).1 hx
  have hquad_perp : ⟪fderiv ℝ (∇ L.innerSupportFun) x v, v⟫ =
      ‖x‖⁻¹ * ⟪fderiv ℝ (∇ L.innerSupportFun) u.1 v_perp, v_perp⟫ := by
    have hv_split : v = v_perp + (⟪x, v⟫ / ‖x‖ ^ 2) • x := by dsimp only [v_perp]; abel
    have h1 : ⟪fderiv ℝ (∇ L.innerSupportFun) x v, v⟫ =
        ⟪fderiv ℝ (∇ L.innerSupportFun) x v_perp, v_perp⟫ := by
      conv_lhs => rw [hv_split]
      rw [map_add, map_smul, hkill, smul_zero, add_zero, inner_add_right, real_inner_smul_right,
        hsymm v_perp x, hkill, inner_zero_right, mul_zero, add_zero]
    conv_lhs => rw [h1, hx_eq]
    rw [ConvexBody.fderiv_gradient_smul_of_pos (ConvexBody.isC2Plus_iff.mp hL).1 hh_hom
      (norm_pos_iff.mp (by rw [mem_sphere_zero_iff_norm.mp u.2]; exact one_pos)) hxn]
    change ⟪‖x‖⁻¹ • fderiv ℝ (∇ L.innerSupportFun) u.1 v_perp, v_perp⟫ = _
    rw [real_inner_smul_left]
  rw [hquad_perp]
  have hproj_nn : 0 ≤ ⟪x, v⟫ / ‖x‖ ^ 2 * ⟪x, v⟫ := by
    rw [show ⟪x, v⟫ / ‖x‖ ^ 2 * ⟪x, v⟫ = ⟪x, v⟫ ^ 2 / ‖x‖ ^ 2 by ring]; positivity
  by_cases hvp : v_perp = 0
  · have hxv_ne : ⟪x, v⟫ ≠ 0 := fun h0 => by
      have : v = 0 := by
        have := sub_eq_zero.mp hvp
        rw [h0, zero_div, zero_smul] at this; exact this
      exact hv this
    rw [hvp, map_zero, inner_zero_left, mul_zero, zero_add,
      show ⟪x, v⟫ / ‖x‖ ^ 2 * ⟪x, v⟫ = ⟪x, v⟫ ^ 2 / ‖x‖ ^ 2 by ring]
    exact div_pos (sq_pos_of_ne_zero hxv_ne) (sq_pos_of_pos hxn)
  · have hpos := (ConvexBody.isC2Plus_iff.mp hL).2 u ⟨v_perp, hv_perp_orth⟩ (fun h0 => hvp (congrArg Subtype.val h0))
    have hpos1 : 0 < ‖x‖⁻¹ * ⟪fderiv ℝ (∇ L.innerSupportFun) u.1 v_perp, v_perp⟫ :=
      mul_pos (inv_pos.mpr hxn) hpos
    linarith

lemma bcdRegMat_det_pos {L : ConvexBody (E (m + 1))} (hL : L.IsC2Plus)
    {x : E (m + 1)} (hx : x ≠ 0) : 0 < (bcdRegMat L.innerSupportFun x).det := by
  have hh := bcdRegMat_isHermitian hL hx
  rw [hh.det_eq_prod_eigenvalues]
  refine Finset.prod_pos fun i _ => ?_
  let v : E (m + 1) := hh.eigenvectorBasis i
  have hv_ne : v ≠ 0 := fun h0 => by
    have := hh.eigenvectorBasis.orthonormal.1 i; rw [show hh.eigenvectorBasis i = 0 from h0, norm_zero] at this
    norm_num at this
  have hpos := bcdRegMat_quad_pos hL hx hv_ne
  let b0 := EuclideanSpace.basisFun (Fin (m + 1)) ℝ
  have hmv : Matrix.toLin b0.toBasis b0.toBasis (bcdRegMat L.innerSupportFun x) v =
      hh.eigenvalues i • v := by
    ext j
    rw [toLin_basisFun_apply]
    have hj := congrFun (hh.mulVec_eigenvectorBasis i) j
    simpa [Matrix.mulVec, dotProduct, v, Pi.smul_apply, smul_eq_mul] using hj
  rw [hmv, real_inner_smul_left, real_inner_self_eq_norm_sq, hh.eigenvectorBasis.orthonormal.1 i,
    one_pow, mul_one] at hpos
  exact hpos

lemma bcdPseudoInv_self_eq_zero {L : ConvexBody (E (m + 1))} (hL : L.IsC2Plus)
    {x : E (m + 1)} (hx : x ≠ 0) : bcdPseudoInv L.innerSupportFun x x = 0 := by
  let b0 := EuclideanSpace.basisFun (Fin (m + 1)) ℝ
  have hdet_ne : (bcdRegMat L.innerSupportFun x).det ≠ 0 := (bcdRegMat_det_pos hL hx).ne'
  have hreg_x : Matrix.toLin b0.toBasis b0.toBasis (bcdRegMat L.innerSupportFun x) x = x := by
    rw [regLin_apply, ConvexBody.fderiv_gradient_self (ConvexBody.isC2Plus_iff.mp hL).1 (fun z _ ht => L.innerSupportFun_smul_of_nonneg z ht) hx,
      zero_add, real_inner_self_eq_norm_sq, div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)), one_smul]
  have hinv_x : Matrix.toLin b0.toBasis b0.toBasis (bcdRegMat L.innerSupportFun x)⁻¹ x = x := by
    conv_lhs => arg 2; rw [← hreg_x]
    rw [← LinearMap.comp_apply, ← Matrix.toLin_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet_ne),
      Matrix.toLin_one, LinearMap.id_apply]
  rw [bcdPseudoInv, bcdPseudoInvMat, map_sub, LinearMap.sub_apply, hinv_x, projLin_apply,
    real_inner_self_eq_norm_sq, div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)), one_smul, sub_self]

lemma bcdPseudoInv_symm {L : ConvexBody (E (m + 1))} (hL : L.IsC2Plus)
    {x : E (m + 1)} (hx : x ≠ 0) (v w : E (m + 1)) :
    ⟪bcdPseudoInv L.innerSupportFun x v, w⟫ = ⟪v, bcdPseudoInv L.innerSupportFun x w⟫ := by
  have hh_reg := bcdRegMat_isHermitian hL hx
  have hh_inv : (bcdRegMat L.innerSupportFun x)⁻¹.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_nonsing_inv, hh_reg]
  have hh_proj : (Matrix.of fun i j : Fin (m + 1) => x i * x j / ‖x‖ ^ 2).IsHermitian := by
    ext i j; simp [mul_comm]
  have hh_B : (bcdPseudoInvMat L.innerSupportFun x).IsHermitian := hh_inv.sub hh_proj
  let b0 := EuclideanSpace.basisFun (Fin (m + 1)) ℝ
  have htoLin : ∀ M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ, M.IsHermitian →
      ⟪Matrix.toLin b0.toBasis b0.toBasis M v, w⟫ = ⟪v, Matrix.toLin b0.toBasis b0.toBasis M w⟫ := fun M hM => by
    dsimp only [b0]
    rw [PiLp.inner_apply, PiLp.inner_apply]
    change ∑ i : Fin (m + 1), w i * (Matrix.toLin (EuclideanSpace.basisFun (Fin (m + 1)) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin (m + 1)) ℝ).toBasis M v) i =
      ∑ i : Fin (m + 1), (Matrix.toLin (EuclideanSpace.basisFun (Fin (m + 1)) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin (m + 1)) ℝ).toBasis M w) i * v i
    simp_rw [toLin_basisFun_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hMij : M j i = M i j := by
      simpa [Matrix.conjTranspose_apply, star_trivial] using congrFun (congrFun hM i) j
    rw [hMij]; ring
  exact htoLin _ hh_B

lemma bcdPseudoInv_comp_hessian_orth {L : ConvexBody (E (m + 1))} (hL : L.IsC2Plus)
    {x : E (m + 1)} (hx : x ≠ 0) {v : E (m + 1)} (hv : ⟪x, v⟫ = 0) :
    bcdPseudoInv L.innerSupportFun x (fderiv ℝ (∇ L.innerSupportFun) x v) = v ∧
    fderiv ℝ (∇ L.innerSupportFun) x (bcdPseudoInv L.innerSupportFun x v) = v := by
  let b0 := EuclideanSpace.basisFun (Fin (m + 1)) ℝ
  have hdet_ne : (bcdRegMat L.innerSupportFun x).det ≠ 0 := (bcdRegMat_det_pos hL hx).ne'
  have hh_hom : ∀ z (t : ℝ), 0 ≤ t → L.innerSupportFun (t • z) = t * L.innerSupportFun z :=
    fun z _ ht => L.innerSupportFun_smul_of_nonneg z ht
  have hsymm := ConvexBody.inner_fderiv_gradient_symm (ConvexBody.isC2Plus_iff.mp hL).1 hx
  have hkill := ConvexBody.fderiv_gradient_self (ConvexBody.isC2Plus_iff.mp hL).1 hh_hom hx
  have hHv_orth : ⟪x, fderiv ℝ (∇ L.innerSupportFun) x v⟫ = 0 := by
    rw [← hsymm, hkill, inner_zero_left]
  have hreg_v : Matrix.toLin b0.toBasis b0.toBasis (bcdRegMat L.innerSupportFun x) v =
      fderiv ℝ (∇ L.innerSupportFun) x v := by
    rw [regLin_apply, hv, zero_div, zero_smul, add_zero]
  constructor
  · rw [bcdPseudoInv, bcdPseudoInvMat, map_sub, LinearMap.sub_apply, projLin_apply, hHv_orth,
      zero_div, zero_smul, sub_zero, ← hreg_v, ← LinearMap.comp_apply, ← Matrix.toLin_mul,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet_ne), Matrix.toLin_one, LinearMap.id_apply]
  · have hBv_orth : ⟪x, bcdPseudoInv L.innerSupportFun x v⟫ = 0 := by
      rw [← bcdPseudoInv_symm hL hx, bcdPseudoInv_self_eq_zero hL hx, inner_zero_left]
    have hreg_Bv : Matrix.toLin b0.toBasis b0.toBasis (bcdRegMat L.innerSupportFun x)
        (bcdPseudoInv L.innerSupportFun x v) = fderiv ℝ (∇ L.innerSupportFun) x
          (bcdPseudoInv L.innerSupportFun x v) := by
      rw [regLin_apply, hBv_orth, zero_div, zero_smul, add_zero]
    rw [← hreg_Bv]
    have hBv_eq : bcdPseudoInv L.innerSupportFun x v =
        Matrix.toLin b0.toBasis b0.toBasis (bcdRegMat L.innerSupportFun x)⁻¹ v := by
      rw [bcdPseudoInv, bcdPseudoInvMat, map_sub, LinearMap.sub_apply, projLin_apply, hv,
        zero_div, zero_smul, sub_zero]
    rw [hBv_eq, ← LinearMap.comp_apply, ← Matrix.toLin_mul,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet_ne), Matrix.toLin_one, LinearMap.id_apply]

lemma bcdPseudoInv_pos_of_orth {L : ConvexBody (E (m + 1))} (hL : L.IsC2Plus)
    {x : E (m + 1)} (hx : x ≠ 0) {v : E (m + 1)} (hv : v ≠ 0) (horth : ⟪x, v⟫ = 0) :
    0 < ⟪bcdPseudoInv L.innerSupportFun x v, v⟫ := by
  set w := bcdPseudoInv L.innerSupportFun x v
  have hHw : fderiv ℝ (∇ L.innerSupportFun) x w = v :=
    (bcdPseudoInv_comp_hessian_orth hL hx horth).2
  have hw_ne : w ≠ 0 := fun h0 => hv (by rw [← hHw, h0, map_zero])
  have hw_orth : ⟪x, w⟫ = 0 := by
    dsimp only [w]; rw [← bcdPseudoInv_symm hL hx, bcdPseudoInv_self_eq_zero hL hx, inner_zero_left]
  have hpos := bcdRegMat_quad_pos hL hx hw_ne
  rw [regLin_apply, hw_orth, zero_div, zero_smul, add_zero, hHw, real_inner_comm] at hpos
  exact hpos

lemma continuousOn_bcdPseudoInvMat {L : ConvexBody (E (m + 1))} (hL : L.IsC2Plus) :
    ContinuousOn (bcdPseudoInvMat L.innerSupportFun) ({0}ᶜ : Set (E (m + 1))) := by
  let b0 := EuclideanSpace.basisFun (Fin (m + 1)) ℝ
  have hfd_cont : ContinuousOn (fderiv ℝ (∇ L.innerSupportFun)) ({0}ᶜ : Set (E (m + 1))) := by
    have h1 : ContDiffOn ℝ 1 (∇ L.innerSupportFun) ({0}ᶜ : Set (E (m + 1))) :=
      (toDual ℝ (E (m + 1))).symm.contDiff.comp_contDiffOn
        ((ConvexBody.isC2Plus_iff.mp hL).1.fderiv_of_isOpen isClosed_singleton.isOpen_compl le_rfl)
    exact h1.continuousOn_fderiv_of_isOpen isClosed_singleton.isOpen_compl le_rfl
  have hproj_cont : ContinuousOn
      (fun x : E (m + 1) => Matrix.of fun i j : Fin (m + 1) => (x i * x j) / ‖x‖ ^ 2)
      ({0}ᶜ : Set (E (m + 1))) := by
    refine continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => ?_
    exact (((PiLp.continuous_apply 2 _ i).mul (PiLp.continuous_apply 2 _ j)).continuousOn).div
      ((continuous_norm.pow 2).continuousOn) fun x hx => pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  have hreg_cont : ContinuousOn (bcdRegMat L.innerSupportFun) ({0}ᶜ : Set (E (m + 1))) := by
    have hT_cont : ContinuousOn
        (fun x : E (m + 1) => LinearMap.toMatrix b0.toBasis b0.toBasis
          (fderiv ℝ (∇ L.innerSupportFun) x).toLinearMap) ({0}ᶜ : Set (E (m + 1))) := by
      refine continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => ?_
      have hentry : ∀ x : E (m + 1),
          LinearMap.toMatrix b0.toBasis b0.toBasis (fderiv ℝ (∇ L.innerSupportFun) x).toLinearMap i j =
            (fderiv ℝ (∇ L.innerSupportFun) x (EuclideanSpace.single j (1 : ℝ))) i := fun x =>
        toMatrix_basisFun_apply _ i j
      simp_rw [hentry]
      exact (PiLp.continuous_apply 2 _ i).comp_continuousOn
        ((hfd_cont.clm_apply continuousOn_const))
    exact hT_cont.add hproj_cont
  have hdet_cont : ContinuousOn (fun x => (bcdRegMat L.innerSupportFun x).det)
      ({0}ᶜ : Set (E (m + 1))) :=
    Continuous.comp_continuousOn (continuous_id.matrix_det) hreg_cont
  have hadj_cont : ContinuousOn (fun x => (bcdRegMat L.innerSupportFun x).adjugate)
      ({0}ᶜ : Set (E (m + 1))) := by
    refine continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => ?_
    have hfun : (fun x => (bcdRegMat L.innerSupportFun x).adjugate i j) =
        fun x => ((bcdRegMat L.innerSupportFun x).updateRow j (Pi.single i (1 : ℝ))).det :=
      funext fun x => Matrix.adjugate_apply _ i j
    rw [hfun]
    refine Continuous.comp_continuousOn (continuous_id.matrix_det)
      (continuousOn_pi.mpr fun a => continuousOn_pi.mpr fun b => ?_)
    by_cases ha : a = j
    · subst ha; simpa [Matrix.updateRow_self] using continuousOn_const
    · simp only [Matrix.updateRow_ne ha]
      exact (continuous_apply_apply a b).comp_continuousOn hreg_cont
  have hinv_cont : ContinuousOn (fun x => (bcdRegMat L.innerSupportFun x)⁻¹)
      ({0}ᶜ : Set (E (m + 1))) := by
    have hfun : ∀ x ∈ ({0}ᶜ : Set (E (m + 1))),
        (bcdRegMat L.innerSupportFun x)⁻¹ =
          ((bcdRegMat L.innerSupportFun x).det)⁻¹ • (bcdRegMat L.innerSupportFun x).adjugate :=
      fun x _ => by rw [Matrix.inv_def, Ring.inverse_eq_inv']
    exact ((hdet_cont.inv₀ fun x hx => (bcdRegMat_det_pos hL hx).ne').smul hadj_cont).congr hfun
  exact hinv_cont.sub hproj_cont

/-- Orthogonal equivariance of `bcdPseudoInv`: if `h_Q(z) = h(Q z)`, then
`B_{h_Q, z} = Q⁻¹ ∘ B_{h, Q z} ∘ Q`. -/
lemma bcdPseudoInv_comp_orth {L : ConvexBody (E (m + 1))} (hL : L.IsC2Plus)
    (Q : E (m + 1) ≃ₗᵢ[ℝ] E (m + 1)) {z : E (m + 1)} (hz : z ≠ 0) :
    bcdPseudoInv (fun w => L.innerSupportFun (Q w)) z =
      Q.symm.toLinearEquiv.toLinearMap.comp
        ((bcdPseudoInv L.innerSupportFun (Q z)).comp Q.toLinearEquiv.toLinearMap) := by
  have hQz : Q z ≠ 0 := fun h0 => hz (by simpa using congrArg Q.symm h0)
  have hgrad_Q : ∀ w ≠ 0, ∇ (fun y => L.innerSupportFun (Q y)) w = Q.symm (∇ L.innerSupportFun (Q w)) := by
    intro w hw
    have hQw : Q w ≠ 0 := fun h0 => hw (by simpa using congrArg Q.symm h0)
    have hdiff : DifferentiableAt ℝ L.innerSupportFun (Q w) :=
      ((ConvexBody.isC2Plus_iff.mp hL).1.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hQw)).differentiableAt (by norm_num)
    have hfd := hdiff.hasGradientAt.hasFDerivAt.comp w Q.toContinuousLinearMap.hasFDerivAt
    have hgr : HasGradientAt (fun y => L.innerSupportFun (Q y)) (Q.symm (∇ L.innerSupportFun (Q w))) w := by
      rw [hasGradientAt_iff_hasFDerivAt]
      refine hfd.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
      change ⟪∇ L.innerSupportFun (Q w), Q v⟫ = ⟪Q.symm (∇ L.innerSupportFun (Q w)), v⟫
      conv_rhs => rw [← Q.inner_map_map, Q.apply_symm_apply]
    exact hgr.gradient
  have hfd_grad_Q : fderiv ℝ (∇ (fun y => L.innerSupportFun (Q y))) z =
      Q.symm.toContinuousLinearMap.comp
        ((fderiv ℝ (∇ L.innerSupportFun) (Q z)).comp Q.toContinuousLinearMap) := by
    have hgr_diff : DifferentiableAt ℝ (∇ L.innerSupportFun) (Q z) := by
      have h1 : ContDiffOn ℝ 1 (∇ L.innerSupportFun) ({0}ᶜ : Set (E (m + 1))) :=
        (toDual ℝ (E (m + 1))).symm.contDiff.comp_contDiffOn
          ((ConvexBody.isC2Plus_iff.mp hL).1.fderiv_of_isOpen isClosed_singleton.isOpen_compl le_rfl)
      exact (h1.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hQz)).differentiableAt one_ne_zero
    have hev : ∇ (fun y => L.innerSupportFun (Q y)) =ᶠ[𝓝 z]
        fun y => Q.symm (∇ L.innerSupportFun (Q y)) :=
      Filter.eventually_of_mem (isClosed_singleton.isOpen_compl.mem_nhds hz) fun w hw => hgrad_Q w hw
    rw [hev.fderiv_eq]
    exact (Q.symm.toContinuousLinearMap.hasFDerivAt.comp z
      (hgr_diff.hasFDerivAt.comp z Q.toContinuousLinearMap.hasFDerivAt)).fderiv
  -- Compare `bcdRegMat` of `h ∘ Q` at `z` with conjugation of `bcdRegMat` of `h` at `Q z`.
  let b0 := EuclideanSpace.basisFun (Fin (m + 1)) ℝ
  let M_Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    LinearMap.toMatrix b0.toBasis b0.toBasis Q.toLinearEquiv.toLinearMap
  let M_Qi : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    LinearMap.toMatrix b0.toBasis b0.toBasis Q.symm.toLinearEquiv.toLinearMap
  have hMQ_mul : M_Qi * M_Q = 1 := by
    rw [← LinearMap.toMatrix_comp, show Q.symm.toLinearEquiv.toLinearMap.comp Q.toLinearEquiv.toLinearMap =
      LinearMap.id from LinearMap.ext fun v => Q.symm_apply_apply v, LinearMap.toMatrix_id]
  have hMQ_mul' : M_Q * M_Qi = 1 := by
    rw [← LinearMap.toMatrix_comp, show Q.toLinearEquiv.toLinearMap.comp Q.symm.toLinearEquiv.toLinearMap =
      LinearMap.id from LinearMap.ext fun v => Q.apply_symm_apply v, LinearMap.toMatrix_id]
  have hreg_conj : bcdRegMat (fun y => L.innerSupportFun (Q y)) z =
      M_Qi * bcdRegMat L.innerSupportFun (Q z) * M_Q := by
    apply (Matrix.toLin b0.toBasis b0.toBasis).injective
    refine LinearMap.ext fun v => ?_
    rw [Matrix.toLin_mul b0.toBasis b0.toBasis b0.toBasis,
      Matrix.toLin_mul b0.toBasis b0.toBasis b0.toBasis, Matrix.toLin_toMatrix, Matrix.toLin_toMatrix]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    change Matrix.toLin b0.toBasis b0.toBasis (bcdRegMat (fun y => L.innerSupportFun (Q y)) z) v =
      Q.symm (Matrix.toLin b0.toBasis b0.toBasis (bcdRegMat L.innerSupportFun (Q z)) (Q v))
    rw [regLin_apply, regLin_apply, hfd_grad_Q]
    simp only [ContinuousLinearMap.comp_apply, Q.norm_map, Q.inner_map_map, map_add, map_smul]
    change Q.symm (fderiv ℝ (∇ L.innerSupportFun) (Q z) (Q v)) + (⟪z, v⟫ / ‖z‖ ^ 2) • z =
      Q.symm (fderiv ℝ (∇ L.innerSupportFun) (Q z) (Q v)) + (⟪z, v⟫ / ‖z‖ ^ 2) • Q.symm (Q z)
    rw [Q.symm_apply_apply]
  have hdet_ne : (bcdRegMat L.innerSupportFun (Q z)).det ≠ 0 := (bcdRegMat_det_pos hL hQz).ne'
  have hinv_conj : (bcdRegMat (fun y => L.innerSupportFun (Q y)) z)⁻¹ =
      M_Qi * (bcdRegMat L.innerSupportFun (Q z))⁻¹ * M_Q := by
    have hmul : (bcdRegMat (fun y => L.innerSupportFun (Q y)) z) *
        (M_Qi * (bcdRegMat L.innerSupportFun (Q z))⁻¹ * M_Q) = 1 := by
      rw [hreg_conj]
      calc M_Qi * bcdRegMat L.innerSupportFun (Q z) * M_Q *
            (M_Qi * (bcdRegMat L.innerSupportFun (Q z))⁻¹ * M_Q)
          = M_Qi * bcdRegMat L.innerSupportFun (Q z) * (M_Q * M_Qi) *
            (bcdRegMat L.innerSupportFun (Q z))⁻¹ * M_Q := by simp only [Matrix.mul_assoc]
        _ = M_Qi * (bcdRegMat L.innerSupportFun (Q z) * (bcdRegMat L.innerSupportFun (Q z))⁻¹) * M_Q := by
            rw [hMQ_mul', Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = M_Qi * M_Q := by
            rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet_ne), Matrix.mul_one]
        _ = 1 := hMQ_mul
    exact Matrix.inv_eq_right_inv hmul
  refine LinearMap.ext fun v => ?_
  rw [bcdPseudoInv, bcdPseudoInvMat, hinv_conj, map_sub, LinearMap.sub_apply,
    Matrix.toLin_mul b0.toBasis b0.toBasis b0.toBasis,
    Matrix.toLin_mul b0.toBasis b0.toBasis b0.toBasis,
    Matrix.toLin_toMatrix, Matrix.toLin_toMatrix, projLin_apply]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  change Q.symm (Matrix.toLin b0.toBasis b0.toBasis (bcdRegMat L.innerSupportFun (Q z))⁻¹ (Q v)) -
      (⟪z, v⟫ / ‖z‖ ^ 2) • z =
    Q.symm (bcdPseudoInv L.innerSupportFun (Q z) (Q v))
  rw [bcdPseudoInv, bcdPseudoInvMat, map_sub, LinearMap.sub_apply, projLin_apply, map_sub,
    map_smul, Q.norm_map, Q.inner_map_map, Q.symm_apply_apply]

end PseudoInv

/-! ### Section 2: Coordinate-Free BCD Operator & Strong Maximum Principle -/

section BCDOperatorDef

variable {m : ℕ}

/-- Coordinate-free Brendle–Choi–Daskalopoulos second-order elliptic operator on `E (m + 1) \ {0}`:
`bcdOp α β h ψ x = α * h x * tr(B_x ∘ D² ψ(x)) + β * ⟪B_x (∇ h x), ∇ ψ x⟫`. -/
def bcdOp (α β : ℝ) (h ψ : E (m + 1) → ℝ) (x : E (m + 1)) : ℝ :=
  α * h x * LinearMap.trace ℝ (E (m + 1))
      ((bcdPseudoInv h x).comp (fderiv ℝ (∇ ψ) x).toLinearMap) +
    β * ⟪bcdPseudoInv h x (∇ h x), ∇ ψ x⟫

/-- Orthogonal invariance of `bcdOp`. -/
lemma bcdOp_comp_orth {L : ConvexBody (E (m + 1))} (hL : L.IsC2Plus)
    (α β : ℝ) {ψ : E (m + 1) → ℝ} (hψ : ContDiffOn ℝ 2 ψ ({0}ᶜ : Set (E (m + 1))))
    (Q : E (m + 1) ≃ₗᵢ[ℝ] E (m + 1)) {z : E (m + 1)} (hz : z ≠ 0) :
    bcdOp α β (fun w => L.innerSupportFun (Q w)) (fun w => ψ (Q w)) z =
      bcdOp α β L.innerSupportFun ψ (Q z) := by
  have hQz : Q z ≠ 0 := fun h0 => hz (by simpa using congrArg Q.symm h0)
  have hgrad_comp : ∀ {f : E (m + 1) → ℝ}, ContDiffOn ℝ 2 f ({0}ᶜ : Set (E (m + 1))) →
      ∀ w ≠ 0, ∇ (fun y => f (Q y)) w = Q.symm (∇ f (Q w)) := fun {f} hf w hw => by
    have hQw : Q w ≠ 0 := fun h0 => hw (by simpa using congrArg Q.symm h0)
    have hdiff : DifferentiableAt ℝ f (Q w) :=
      (hf.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hQw)).differentiableAt (by norm_num)
    have hfd := hdiff.hasGradientAt.hasFDerivAt.comp w Q.toContinuousLinearMap.hasFDerivAt
    have hgr : HasGradientAt (fun y => f (Q y)) (Q.symm (∇ f (Q w))) w := by
      rw [hasGradientAt_iff_hasFDerivAt]
      refine hfd.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
      change ⟪∇ f (Q w), Q v⟫ = ⟪Q.symm (∇ f (Q w)), v⟫
      conv_rhs => rw [← Q.inner_map_map, Q.apply_symm_apply]
    exact hgr.gradient
  have hfd_grad_ψ : fderiv ℝ (∇ (fun y => ψ (Q y))) z =
      Q.symm.toContinuousLinearMap.comp
        ((fderiv ℝ (∇ ψ) (Q z)).comp Q.toContinuousLinearMap) := by
    have hgr_diff : DifferentiableAt ℝ (∇ ψ) (Q z) := by
      have h1 : ContDiffOn ℝ 1 (∇ ψ) ({0}ᶜ : Set (E (m + 1))) :=
        (toDual ℝ (E (m + 1))).symm.contDiff.comp_contDiffOn
          (hψ.fderiv_of_isOpen isClosed_singleton.isOpen_compl le_rfl)
      exact (h1.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hQz)).differentiableAt one_ne_zero
    have hev : ∇ (fun y => ψ (Q y)) =ᶠ[𝓝 z] fun y => Q.symm (∇ ψ (Q y)) :=
      Filter.eventually_of_mem (isClosed_singleton.isOpen_compl.mem_nhds hz) fun w hw => hgrad_comp hψ w hw
    rw [hev.fderiv_eq]
    exact (Q.symm.toContinuousLinearMap.hasFDerivAt.comp z
      (hgr_diff.hasFDerivAt.comp z Q.toContinuousLinearMap.hasFDerivAt)).fderiv
  rw [bcdOp, bcdOp, bcdPseudoInv_comp_orth hL Q hz, hgrad_comp (ConvexBody.isC2Plus_iff.mp hL).1 z hz, hgrad_comp hψ z hz, hfd_grad_ψ]
  congr 1
  · congr 1
    have hcomp_eq : (Q.symm.toLinearEquiv.toLinearMap.comp
        ((bcdPseudoInv L.innerSupportFun (Q z)).comp Q.toLinearEquiv.toLinearMap)).comp
          (Q.symm.toContinuousLinearMap.comp
            ((fderiv ℝ (∇ ψ) (Q z)).comp Q.toContinuousLinearMap)).toLinearMap =
        Q.symm.toLinearEquiv.conj
          ((bcdPseudoInv L.innerSupportFun (Q z)).comp (fderiv ℝ (∇ ψ) (Q z)).toLinearMap) := by
      refine LinearMap.ext fun v => ?_
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, ContinuousLinearMap.coe_coe,
        ContinuousLinearMap.comp_apply, LinearEquiv.conj_apply]
      change Q.symm (bcdPseudoInv L.innerSupportFun (Q z)
        (Q (Q.symm (fderiv ℝ (∇ ψ) (Q z) (Q v))))) = _
      rw [Q.apply_symm_apply]; rfl
    rw [hcomp_eq, LinearMap.trace_conj']
  · congr 1
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    change ⟪Q.symm (bcdPseudoInv L.innerSupportFun (Q z) (Q (Q.symm (∇ L.innerSupportFun (Q z))))),
      Q.symm (∇ ψ (Q z))⟫ = _
    rw [Q.apply_symm_apply, Q.symm.inner_map_map]

/-- Evaluation of `bcdOp` at `northPoleVec m` in a chart where `D² u(0)` is diagonal with
entries `r i > 0`. -/
lemma bcdOp_eq_diag_sum {L : ConvexBody (E (m + 1))} (hL : L.IsC2Plus)
    {α β : ℝ} {ψ : E (m + 1) → ℝ}
    (hψ_cd : ContDiffOn ℝ 2 ψ ({0}ᶜ : Set (E (m + 1))))
    (_hψ_hom : ∀ z (t : ℝ), 0 < t → ψ (t • z) = ψ z)
    {r : Fin m → ℝ} (hr : ∀ i, 0 < r i)
    (hdiag : ∀ i : Fin m,
      fderiv ℝ (∇ (gnomonicSupportFn L (LinearIsometryEquiv.refl ℝ (E (m + 1))))) 0
        (EuclideanSpace.single i 1) = r i • EuclideanSpace.single i 1) :
    let u := gnomonicSupportFn L (LinearIsometryEquiv.refl ℝ (E (m + 1)))
    let ψ_c : E m → ℝ := fun y => ψ (gnomonicLift y)
    bcdOp α β L.innerSupportFun ψ (northPoleVec m) =
      α * u 0 * ∑ i : Fin m, (r i)⁻¹ *
          fderiv ℝ (fderiv ℝ ψ_c) 0 (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) +
        β * ∑ i : Fin m, (r i)⁻¹ *
          fderiv ℝ u 0 (EuclideanSpace.single i 1) * fderiv ℝ ψ_c 0 (EuclideanSpace.single i 1) := by
  intro u ψ_c
  have hnp_ne : northPoleVec m ≠ 0 := norm_pos_iff.mp (by rw [norm_northPoleVec]; exact one_pos)
  have hu_eq : u = fun y => L.innerSupportFun (gnomonicLift y) := funext fun y => by
    dsimp only [u, gnomonicSupportFn]; exact supportFn_eq_innerSupportFun L _
  have hu0 : u 0 = L.innerSupportFun (northPoleVec m) := by
    rw [hu_eq]; simp [gnomonicLift]
  -- Gradient & Hessian of `u` and `ψ_c` at `0` agree with the tangential parts of `h` and `ψ` at `northPoleVec m`.
  have hgrad_chart : ∀ {f : E (m + 1) → ℝ}, ContDiffOn ℝ 2 f ({0}ᶜ : Set (E (m + 1))) →
      ∀ y : E m, ∇ (fun z => f (gnomonicLift z)) y = gnomonicProj m (∇ f (gnomonicLift y)) := fun {f} hf y => by
    have hd : DifferentiableAt ℝ f (gnomonicLift y) :=
      (hf.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds (gnomonicLift_ne_zero y))).differentiableAt (by norm_num)
    have hfd := hd.hasGradientAt.hasFDerivAt.comp y (hasFDerivAt_gnomonicLift y)
    have hgr : HasGradientAt (fun z => f (gnomonicLift z)) (gnomonicProj m (∇ f (gnomonicLift y))) y := by
      rw [hasGradientAt_iff_hasFDerivAt]
      refine hfd.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
      change ⟪∇ f (gnomonicLift y), gnomonicEmbed m v⟫ = ⟪gnomonicProj m (∇ f (gnomonicLift y)), v⟫
      rw [← inner_gnomonicEmbed_right]
    exact hgr.gradient
  have hhess_chart : ∀ {f : E (m + 1) → ℝ}, ContDiffOn ℝ 2 f ({0}ᶜ : Set (E (m + 1))) →
      fderiv ℝ (∇ (fun z => f (gnomonicLift z))) 0 =
        (gnomonicProj m).toContinuousLinearMap.comp
          ((fderiv ℝ (∇ f) (northPoleVec m)).comp (gnomonicEmbed m).toContinuousLinearMap) := fun {f} hf => by
    have h1 : ContDiffOn ℝ 1 (∇ f) ({0}ᶜ : Set (E (m + 1))) :=
      (toDual ℝ (E (m + 1))).symm.contDiff.comp_contDiffOn
        (hf.fderiv_of_isOpen isClosed_singleton.isOpen_compl le_rfl)
    have hgd : DifferentiableAt ℝ (∇ f) (northPoleVec m) :=
      (h1.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hnp_ne)).differentiableAt one_ne_zero
    have hgd' : HasFDerivAt (∇ f) (fderiv ℝ (∇ f) (northPoleVec m)) (gnomonicLift (0 : E m)) := by
      simpa [gnomonicLift] using hgd.hasFDerivAt
    rw [show ∇ (fun z => f (gnomonicLift z)) = fun z => gnomonicProj m (∇ f (gnomonicLift z)) from
      funext (hgrad_chart hf)]
    exact ((gnomonicProj m).toContinuousLinearMap.hasFDerivAt.comp 0
      (hgd'.comp 0 (hasFDerivAt_gnomonicLift 0))).fderiv
  -- Compute `bcdPseudoInv L.innerSupportFun (northPoleVec m)` on the standard basis `b0`!
  let b0 := EuclideanSpace.basisFun (Fin (m + 1)) ℝ
  have hb0_eq : ∀ j : Fin (m + 1), b0 j = EuclideanSpace.single j (1 : ℝ) := fun j =>
    EuclideanSpace.basisFun_apply (Fin (m + 1)) ℝ j
  have hB_cast : ∀ i : Fin m,
      bcdPseudoInv L.innerSupportFun (northPoleVec m) (b0 i.castSucc) = (r i)⁻¹ • b0 i.castSucc := fun i => by
    have horth : ⟪northPoleVec m, b0 i.castSucc⟫ = 0 := by
      have hne : i.castSucc ≠ Fin.last m := Fin.castSucc_ne_last i
      rw [hb0_eq, EuclideanSpace.inner_single_right, one_mul, northPoleVec]
      exact Pi.single_eq_of_ne hne 1
    have hHe : fderiv ℝ (∇ L.innerSupportFun) (northPoleVec m) (b0 i.castSucc) = r i • b0 i.castSucc := by
      have hsymm := ConvexBody.inner_fderiv_gradient_symm (ConvexBody.isC2Plus_iff.mp hL).1 hnp_ne
      have hkill := ConvexBody.fderiv_gradient_self (ConvexBody.isC2Plus_iff.mp hL).1
        (fun z _ ht => L.innerSupportFun_smul_of_nonneg z ht) hnp_ne
      have hlast : (fderiv ℝ (∇ L.innerSupportFun) (northPoleVec m) (b0 i.castSucc)) (Fin.last m) = 0 := by
        have h1 : ⟪northPoleVec m, fderiv ℝ (∇ L.innerSupportFun) (northPoleVec m) (b0 i.castSucc)⟫ = 0 := by
          rw [← hsymm, hkill, inner_zero_left]
        simpa [northPoleVec, EuclideanSpace.inner_single_left] using h1
      have hbi : gnomonicEmbed m (EuclideanSpace.single i (1 : ℝ)) = b0 i.castSucc := by
        rw [hb0_eq]; ext j; refine Fin.lastCases ?_ (fun k => ?_) j
        · simp [(Fin.castSucc_ne_last i).symm]
        · simp
      have hproj : gnomonicProj m (fderiv ℝ (∇ L.innerSupportFun) (northPoleVec m) (b0 i.castSucc)) =
          r i • EuclideanSpace.single i (1 : ℝ) := by
        have h1 := hdiag i
        rw [show gnomonicSupportFn L (LinearIsometryEquiv.refl ℝ (E (m + 1))) =
          fun z => L.innerSupportFun (gnomonicLift z) from hu_eq, hhess_chart (ConvexBody.isC2Plus_iff.mp hL).1] at h1
        simpa [hbi] using h1
      ext j; refine Fin.lastCases ?_ (fun k => ?_) j
      · rw [hlast, PiLp.smul_apply, smul_eq_mul, hb0_eq]
        rw [show (EuclideanSpace.single i.castSucc (1 : ℝ)) (Fin.last m) = 0 from
          Pi.single_eq_of_ne (Fin.castSucc_ne_last i).symm 1, mul_zero]
      · have hk := congrArg (fun z : E m => z k) hproj
        change (fderiv ℝ (∇ L.innerSupportFun) (northPoleVec m) (b0 i.castSucc)) k.castSucc =
          r i * (b0 i.castSucc) k.castSucc
        rw [hb0_eq i.castSucc] at hk ⊢
        simpa [gnomonicProj, Fin.init, Pi.single_apply] using hk
    have hB_H := (bcdPseudoInv_comp_hessian_orth hL hnp_ne horth).1
    rw [hHe, map_smul] at hB_H
    calc bcdPseudoInv L.innerSupportFun (northPoleVec m) (b0 i.castSucc)
        = (r i)⁻¹ • (r i • bcdPseudoInv L.innerSupportFun (northPoleVec m) (b0 i.castSucc)) := by
            rw [smul_smul, inv_mul_cancel₀ (hr i).ne', one_smul]
      _ = (r i)⁻¹ • b0 i.castSucc := by rw [hB_H]
  have hB_last : bcdPseudoInv L.innerSupportFun (northPoleVec m) (b0 (Fin.last m)) = 0 := by
    rw [hb0_eq]; exact bcdPseudoInv_self_eq_zero hL hnp_ne
  -- Compute trace term using basis `b0`.
  have htr : LinearMap.trace ℝ (E (m + 1))
      ((bcdPseudoInv L.innerSupportFun (northPoleVec m)).comp (fderiv ℝ (∇ ψ) (northPoleVec m)).toLinearMap) =
      ∑ i : Fin m, (r i)⁻¹ *
        fderiv ℝ (fderiv ℝ ψ_c) 0 (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
    rw [LinearMap.trace_eq_matrix_trace ℝ b0.toBasis, Matrix.trace, Fin.sum_univ_castSucc]
    have hdiag_last : LinearMap.toMatrix b0.toBasis b0.toBasis
        ((bcdPseudoInv L.innerSupportFun (northPoleVec m)).comp
          (fderiv ℝ (∇ ψ) (northPoleVec m)).toLinearMap) (Fin.last m) (Fin.last m) = 0 := by
      rw [toMatrix_basisFun_apply]
      have hcoord : ∀ v : E (m + 1), v (Fin.last m) = ⟪b0 (Fin.last m), v⟫ := fun v => by
        rw [hb0_eq, EuclideanSpace.inner_single_left, starRingEnd_apply, star_one, one_mul]
      rw [hcoord]
      change ⟪b0 (Fin.last m), bcdPseudoInv L.innerSupportFun (northPoleVec m)
        (fderiv ℝ (∇ ψ) (northPoleVec m) (EuclideanSpace.single (Fin.last m) 1))⟫ = 0
      rw [← bcdPseudoInv_symm hL hnp_ne, hB_last, inner_zero_left]
    rw [Matrix.diag_apply, hdiag_last, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, toMatrix_basisFun_apply]
    have hcoord : ∀ v : E (m + 1), v i.castSucc = ⟪b0 i.castSucc, v⟫ := fun v => by
      rw [hb0_eq, EuclideanSpace.inner_single_left, starRingEnd_apply, star_one, one_mul]
    rw [hcoord]
    change ⟪b0 i.castSucc, bcdPseudoInv L.innerSupportFun (northPoleVec m)
      (fderiv ℝ (∇ ψ) (northPoleVec m) (EuclideanSpace.single i.castSucc 1))⟫ = _
    rw [← hb0_eq i.castSucc, ← bcdPseudoInv_symm hL hnp_ne, hB_cast i, real_inner_smul_left, real_inner_comm]
    congr 1
    have hbi : gnomonicEmbed m (EuclideanSpace.single i (1 : ℝ)) = b0 i.castSucc := by
      rw [hb0_eq]; ext j; refine Fin.lastCases ?_ (fun k => ?_) j
      · simp [(Fin.castSucc_ne_last i).symm]
      · simp
    rw [← TauCeti.inner_hessianOperator_left, ← TauCeti.fderiv_gradient]
    change ⟪fderiv ℝ (∇ ψ) (northPoleVec m) (b0 i.castSucc), b0 i.castSucc⟫ =
      ⟪fderiv ℝ (∇ (fun z => ψ (gnomonicLift z))) 0 (EuclideanSpace.single i 1),
        EuclideanSpace.single i 1⟫
    rw [hhess_chart hψ_cd]
    simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
      LinearIsometry.coe_toContinuousLinearMap, ← inner_gnomonicEmbed_right, hbi]
  -- Compute drift term using basis `b0`.
  have hdrift : ⟪bcdPseudoInv L.innerSupportFun (northPoleVec m) (∇ L.innerSupportFun (northPoleVec m)),
      ∇ ψ (northPoleVec m)⟫ =
      ∑ i : Fin m, (r i)⁻¹ *
        fderiv ℝ u 0 (EuclideanSpace.single i 1) * fderiv ℝ ψ_c 0 (EuclideanSpace.single i 1) := by
    have hexpand : ∇ L.innerSupportFun (northPoleVec m) =
        ∑ j : Fin (m + 1), (∇ L.innerSupportFun (northPoleVec m)) j • b0 j := by
      ext k; rw [ofLp_sum_apply]
      simp_rw [PiLp.smul_apply, smul_eq_mul, hb0_eq]
      simp
    conv_lhs => rw [hexpand, map_sum, Fin.sum_univ_castSucc]
    rw [map_smul, hB_last, smul_zero, add_zero, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, hB_cast i, smul_smul, real_inner_smul_left]
    have hbi : gnomonicEmbed m (EuclideanSpace.single i (1 : ℝ)) = b0 i.castSucc := by
      rw [hb0_eq]; ext j; refine Fin.lastCases ?_ (fun k => ?_) j
      · simp [(Fin.castSucc_ne_last i).symm]
      · simp
    have hcoord_ψ : ⟪b0 i.castSucc, ∇ ψ (northPoleVec m)⟫ =
        fderiv ℝ ψ_c 0 (EuclideanSpace.single i 1) := by
      have hd : DifferentiableAt ℝ ψ_c 0 :=
        ((hψ_cd.comp ((contDiff_gnomonicLift m).of_le (by simp)).contDiffOn
          fun z _ => gnomonicLift_ne_zero z).contDiffAt (isOpen_univ.mem_nhds (mem_univ 0))).differentiableAt (by norm_num)
      have hgr0 : ∇ ψ_c 0 = gnomonicProj m (∇ ψ (northPoleVec m)) := by
        have h0 := hgrad_chart hψ_cd 0
        rw [show gnomonicLift (0 : E m) = northPoleVec m by simp [gnomonicLift]] at h0
        exact h0
      rw [hd.hasGradientAt.hasFDerivAt.fderiv, toDual_apply_apply, hgr0,
        ← inner_gnomonicEmbed_right, hbi, real_inner_comm]
    have hcoord_u : (∇ L.innerSupportFun (northPoleVec m)) i.castSucc =
        fderiv ℝ u 0 (EuclideanSpace.single i 1) := by
      have hd : DifferentiableAt ℝ u 0 := by
        rw [hu_eq]
        exact (((ConvexBody.isC2Plus_iff.mp hL).1.comp ((contDiff_gnomonicLift m).of_le (by simp)).contDiffOn
          fun z _ => gnomonicLift_ne_zero z).contDiffAt (isOpen_univ.mem_nhds (mem_univ 0))).differentiableAt (by norm_num)
      have hgr0 : ∇ u 0 = gnomonicProj m (∇ L.innerSupportFun (northPoleVec m)) := by
        rw [hu_eq]
        have h0 := hgrad_chart (ConvexBody.isC2Plus_iff.mp hL).1 0
        rw [show gnomonicLift (0 : E m) = northPoleVec m by simp [gnomonicLift]] at h0
        exact h0
      rw [hd.hasGradientAt.hasFDerivAt.fderiv, toDual_apply_apply, hgr0,
        ← inner_gnomonicEmbed_right, hbi, real_inner_comm, hb0_eq, EuclideanSpace.inner_single_left,
        starRingEnd_apply, star_one, one_mul]
    rw [hcoord_ψ, hcoord_u]; ring
  rw [bcdOp, ← hu0, htr, hdrift]

private def bcdPhi (m : ℕ) (w : E (m + 1)) : E m :=
  (w (Fin.last m))⁻¹ • gnomonicProj m w

private lemma isOpen_Hpos (m : ℕ) : IsOpen ({w : E (m + 1) | 0 < w (Fin.last m)}) :=
  isOpen_lt continuous_const (PiLp.continuous_apply 2 _ (Fin.last m))

private lemma contDiffOn_bcdPhi (m : ℕ) :
    ContDiffOn ℝ ∞ (bcdPhi m) {w : E (m + 1) | 0 < w (Fin.last m)} := by
  let projLast : E (m + 1) →L[ℝ] ℝ := EuclideanSpace.proj (Fin.last m)
  exact (projLast.contDiff.contDiffOn.inv fun w hw => ne_of_gt hw).smul
    (gnomonicProj m).toContinuousLinearMap.contDiff.contDiffOn

private lemma bcdPhi_gnomonicSphere (y : E m) : bcdPhi m (gnomonicSphere y).1 = y := by
  have hr := norm_gnomonicLift_pos y
  ext j
  have hlast : (gnomonicSphere y).1 (Fin.last m) = ‖gnomonicLift y‖⁻¹ := by
    change (‖gnomonicLift y‖⁻¹ • gnomonicLift y) (Fin.last m) = _; simp
  have hproj : (gnomonicProj m (gnomonicSphere y).1) j = ‖gnomonicLift y‖⁻¹ * y j := by
    change (‖gnomonicLift y‖⁻¹ • gnomonicLift y) j.castSucc = _; simp
  dsimp only [bcdPhi]
  rw [PiLp.smul_apply, smul_eq_mul, hlast, inv_inv, hproj]
  exact mul_inv_cancel_left₀ hr.ne' (y j)

private lemma gnomonicSphere_mem_Hpos (y : E m) :
    (gnomonicSphere y).1 ∈ ({w : E (m + 1) | 0 < w (Fin.last m)}) := by
  change 0 < (‖gnomonicLift y‖⁻¹ • gnomonicLift y) (Fin.last m)
  simp [inv_pos.mpr (norm_gnomonicLift_pos y)]

private lemma fderiv_bcdPhi_gnomonicSphere (y : E m) (v : E (m + 1)) :
    fderiv ℝ (bcdPhi m) (gnomonicSphere y).1 v =
      ‖gnomonicLift y‖ • (gnomonicProj m v - v (Fin.last m) • y) := by
  set w := (gnomonicSphere y).1
  let projLast : E (m + 1) →L[ℝ] ℝ := EuclideanSpace.proj (Fin.last m)
  have hw_last : w (Fin.last m) = ‖gnomonicLift y‖⁻¹ := by
    change (‖gnomonicLift y‖⁻¹ • gnomonicLift y) (Fin.last m) = _; simp
  have hw_proj : gnomonicProj m w = ‖gnomonicLift y‖⁻¹ • y := by
    ext j; change (‖gnomonicLift y‖⁻¹ • gnomonicLift y) j.castSucc = _; simp
  have hinv_d : HasFDerivAt (fun z : E (m + 1) => (z (Fin.last m))⁻¹)
      ((-(w (Fin.last m) ^ 2)⁻¹) • projLast) w := by
    have hw_ne_last : projLast w ≠ 0 := by
      change w (Fin.last m) ≠ 0; rw [hw_last]; exact inv_ne_zero (norm_gnomonicLift_pos y).ne'
    have h1 := (hasDerivAt_inv hw_ne_last).comp_hasFDerivAt w projLast.hasFDerivAt
    exact h1.congr_fderiv (ContinuousLinearMap.ext fun z => rfl)
  have hsmul_d : HasFDerivAt (bcdPhi m)
      ((w (Fin.last m))⁻¹ • (gnomonicProj m).toContinuousLinearMap +
        ((-(w (Fin.last m) ^ 2)⁻¹) • projLast).smulRight (gnomonicProj m w)) w :=
    hinv_d.smul (gnomonicProj m).toContinuousLinearMap.hasFDerivAt
  rw [hsmul_d.fderiv]
  change (w (Fin.last m))⁻¹ • gnomonicProj m v +
      (-(w (Fin.last m) ^ 2)⁻¹ * v (Fin.last m)) • gnomonicProj m w = _
  rw [hw_last, hw_proj, inv_inv, inv_pow, inv_inv, smul_smul, smul_sub, smul_smul]
  have hr := (norm_gnomonicLift_pos y).ne'
  have hcoef : -‖gnomonicLift y‖ ^ 2 * v (Fin.last m) * ‖gnomonicLift y‖⁻¹ =
      -(‖gnomonicLift y‖ * v (Fin.last m)) := by field_simp [hr]
  rw [hcoef, neg_smul, ← sub_eq_add_neg]

private lemma bcdPhi_eq_of_hom {ψQ : E (m + 1) → ℝ}
    (hψQ_hom : ∀ z (t : ℝ), 0 < t → ψQ (t • z) = ψQ z)
    {w : E (m + 1)} (hw : 0 < w (Fin.last m)) :
    ψQ w = ψQ (gnomonicLift (bcdPhi m w)) := by
  have hlift : w (Fin.last m) • gnomonicLift (bcdPhi m w) = w := by
    ext i; refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [gnomonicLift]
    · simp [gnomonicLift, bcdPhi, gnomonicProj, Fin.init, mul_inv_cancel_left₀ (ne_of_gt hw)]
  conv_lhs => rw [← hlift]
  exact hψQ_hom _ _ hw

private lemma bcdPhi_chain2 {ψQ : E (m + 1) → ℝ}
    (hψQ_cd : ContDiffOn ℝ 2 ψQ ({0}ᶜ : Set (E (m + 1))))
    (hψQ_hom : ∀ z (t : ℝ), 0 < t → ψQ (t • z) = ψQ z)
    (y : E m) (v₁ v₂ : E (m + 1)) :
    let ψ_c : E m → ℝ := fun z => ψQ (gnomonicLift z)
    ⟪fderiv ℝ (∇ ψQ) (gnomonicSphere y).1 v₁, v₂⟫ =
      fderiv ℝ (fderiv ℝ ψ_c) y (fderiv ℝ (bcdPhi m) (gnomonicSphere y).1 v₁)
        (fderiv ℝ (bcdPhi m) (gnomonicSphere y).1 v₂) +
      fderiv ℝ ψ_c y (fderiv ℝ (fderiv ℝ (bcdPhi m)) (gnomonicSphere y).1 v₁ v₂) := by
  intro ψ_c
  have hψc_cd : ContDiff ℝ 2 ψ_c := by
    rw [← contDiffOn_univ]
    exact hψQ_cd.comp ((contDiff_gnomonicLift m).of_le (by simp)).contDiffOn fun z _ => gnomonicLift_ne_zero z
  set w := (gnomonicSphere y).1
  have hwH : w ∈ ({z : E (m + 1) | 0 < z (Fin.last m)}) := gnomonicSphere_mem_Hpos y
  have hHpos_open := isOpen_Hpos m
  have hΦ_cd := contDiffOn_bcdPhi m
  have hfd_eq : fderiv ℝ ψQ =ᶠ[𝓝 w] fun z => (fderiv ℝ ψ_c (bcdPhi m z)).comp (fderiv ℝ (bcdPhi m) z) := by
    filter_upwards [hHpos_open.mem_nhds hwH] with z hz
    have hev : ψQ =ᶠ[𝓝 z] fun z' => ψ_c (bcdPhi m z') :=
      Filter.eventually_of_mem (hHpos_open.mem_nhds hz) fun z' hz' => bcdPhi_eq_of_hom hψQ_hom hz'
    rw [hev.fderiv_eq]
    exact ((hψc_cd.differentiable (by norm_num) (bcdPhi m z)).hasFDerivAt.comp z
      ((hΦ_cd.contDiffAt (hHpos_open.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt).fderiv
  have hfun_eq : (fun z => fderiv ℝ ψQ z v₂) =ᶠ[𝓝 w]
      fun z => fderiv ℝ ψ_c (bcdPhi m z) (fderiv ℝ (bcdPhi m) z v₂) :=
    hfd_eq.mono fun z hz => by dsimp only at hz ⊢; rw [hz]; rfl
  have hL : HasFDerivAt (fun z => fderiv ℝ ψQ z v₂)
      ((ContinuousLinearMap.apply ℝ ℝ v₂).comp (fderiv ℝ (fderiv ℝ ψQ) w)) w := by
    have hw0 : w ≠ 0 := norm_pos_iff.mp (by rw [mem_sphere_zero_iff_norm.mp (gnomonicSphere y).2]; exact one_pos)
    have hdiff : DifferentiableAt ℝ (fderiv ℝ ψQ) w :=
      ((hψQ_cd.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hw0)).fderiv_right
        le_rfl).differentiableAt one_ne_zero
    exact (ContinuousLinearMap.apply ℝ ℝ v₂).hasFDerivAt.comp w hdiff.hasFDerivAt
  have hR1 : HasFDerivAt (fun z => fderiv ℝ ψ_c (bcdPhi m z))
      ((fderiv ℝ (fderiv ℝ ψ_c) y).comp (fderiv ℝ (bcdPhi m) w)) w := by
    have h1 : DifferentiableAt ℝ (fderiv ℝ ψ_c) (bcdPhi m w) :=
      ((hψc_cd.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) (bcdPhi m w)
    have h2 := h1.hasFDerivAt.comp w
      ((hΦ_cd.contDiffAt (hHpos_open.mem_nhds hwH)).differentiableAt (by simp)).hasFDerivAt
    rwa [bcdPhi_gnomonicSphere y] at h2
  have hR2 : HasFDerivAt (fun z => fderiv ℝ (bcdPhi m) z v₂)
      ((ContinuousLinearMap.apply ℝ (E m) v₂).comp (fderiv ℝ (fderiv ℝ (bcdPhi m)) w)) w := by
    have h1 : DifferentiableAt ℝ (fderiv ℝ (bcdPhi m)) w :=
      ((hΦ_cd.contDiffAt (hHpos_open.mem_nhds hwH)).fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
    exact (ContinuousLinearMap.apply ℝ (E m) v₂).hasFDerivAt.comp w h1.hasFDerivAt
  have hR := hR1.clm_apply hR2
  have huniq := (hL.congr_of_eventuallyEq hfun_eq.symm).unique hR
  have hv1 := DFunLike.congr_fun huniq v₁
  have hΦw : bcdPhi m w = y := bcdPhi_gnomonicSphere y
  simp only [clm_add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    ContinuousLinearMap.flip_apply, hΦw] at hv1
  rw [TauCeti.fderiv_gradient, TauCeti.inner_hessianOperator_left]
  linarith [hv1]

private def bcdChartA (α : ℝ) (hQ : E (m + 1) → ℝ) (y : E m) : Matrix (Fin m) (Fin m) ℝ :=
  let b0 := EuclideanSpace.basisFun (Fin (m + 1)) ℝ
  Matrix.of fun i j =>
    α * hQ (gnomonicSphere y).1 * ∑ k : Fin (m + 1),
      (fderiv ℝ (bcdPhi m) (gnomonicSphere y).1 (bcdPseudoInv hQ (gnomonicSphere y).1 (b0 k))) i *
        (fderiv ℝ (bcdPhi m) (gnomonicSphere y).1 (b0 k)) j

private def bcdChartB (α β : ℝ) (hQ : E (m + 1) → ℝ) (y : E m) : E m :=
  let b0 := EuclideanSpace.basisFun (Fin (m + 1)) ℝ
  (α * hQ (gnomonicSphere y).1) • (∑ k : Fin (m + 1),
    fderiv ℝ (fderiv ℝ (bcdPhi m)) (gnomonicSphere y).1
      (bcdPseudoInv hQ (gnomonicSphere y).1 (b0 k)) (b0 k)) +
  β • fderiv ℝ (bcdPhi m) (gnomonicSphere y).1
    (bcdPseudoInv hQ (gnomonicSphere y).1 (∇ hQ (gnomonicSphere y).1))

private lemma bcdChart_op_eq {L : ConvexBody (E (m + 1))} (hL : L.IsC2Plus)
    (α β : ℝ) {ψ : E (m + 1) → ℝ} (hψ_cd : ContDiffOn ℝ 2 ψ ({0}ᶜ : Set (E (m + 1))))
    (hψ_hom : ∀ z (t : ℝ), 0 < t → ψ (t • z) = ψ z)
    (Q : E (m + 1) ≃ₗᵢ[ℝ] E (m + 1)) (y : E m) :
    let hQ : E (m + 1) → ℝ := fun w => L.innerSupportFun (Q w)
    let ψ_c : E m → ℝ := fun z => ψ (Q (gnomonicLift z))
    bcdOp α β L.innerSupportFun ψ (Q (gnomonicSphere y).1) =
      ∑ i : Fin m, ∑ j : Fin m, bcdChartA α hQ y i j *
        fderiv ℝ (fderiv ℝ ψ_c) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
      fderiv ℝ ψ_c y (bcdChartB α β hQ y) := by
  intro hQ ψ_c
  let ψQ : E (m + 1) → ℝ := fun w => ψ (Q w)
  have hψQ_cd : ContDiffOn ℝ 2 ψQ ({0}ᶜ : Set (E (m + 1))) :=
    hψ_cd.comp Q.toContinuousLinearMap.contDiff.contDiffOn fun w hw h0 =>
      hw (by simpa using congrArg Q.symm h0)
  have hψQ_hom : ∀ z (t : ℝ), 0 < t → ψQ (t • z) = ψQ z := fun z t ht => by
    dsimp only [ψQ]; rw [map_smul]; exact hψ_hom _ _ ht
  have hψc_cd : ContDiff ℝ 2 ψ_c := by
    rw [← contDiffOn_univ]
    exact hψQ_cd.comp ((contDiff_gnomonicLift m).of_le (by simp)).contDiffOn fun z _ => gnomonicLift_ne_zero z
  let b0 := EuclideanSpace.basisFun (Fin (m + 1)) ℝ
  set w := (gnomonicSphere y).1
  have hw_ne : w ≠ 0 := norm_pos_iff.mp (by rw [mem_sphere_zero_iff_norm.mp (gnomonicSphere y).2]; exact one_pos)
  rw [← bcdOp_comp_orth hL α β hψ_cd Q hw_ne, bcdOp]
  have htr_eq : LinearMap.trace ℝ (E (m + 1))
      ((bcdPseudoInv hQ w).comp (fderiv ℝ (∇ ψQ) w).toLinearMap) =
      ∑ k : Fin (m + 1), ⟪fderiv ℝ (∇ ψQ) w (bcdPseudoInv hQ w (b0 k)), b0 k⟫ := by
    rw [LinearMap.trace_eq_matrix_trace ℝ b0.toBasis, Matrix.trace]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.diag_apply, toMatrix_basisFun_apply]
    have hb0k : b0 k = EuclideanSpace.single k (1 : ℝ) := EuclideanSpace.basisFun_apply _ _ k
    have hcoord : ∀ v : E (m + 1), v k = ⟪b0 k, v⟫ := fun v => by
      rw [hb0k, EuclideanSpace.inner_single_left, starRingEnd_apply, star_one, one_mul]
    have hBw_symm : ∀ u v : E (m + 1), ⟪bcdPseudoInv hQ w u, v⟫ = ⟪u, bcdPseudoInv hQ w v⟫ := fun u v => by
      dsimp only [hQ]; rw [bcdPseudoInv_comp_orth hL Q hw_ne]
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      change ⟪Q.symm (bcdPseudoInv L.innerSupportFun (Q w) (Q u)), v⟫ =
        ⟪u, Q.symm (bcdPseudoInv L.innerSupportFun (Q w) (Q v))⟫
      conv_lhs => rw [← Q.inner_map_map, Q.apply_symm_apply]
      conv_rhs => rw [← Q.inner_map_map, Q.apply_symm_apply]
      exact bcdPseudoInv_symm hL (fun h0 => hw_ne (by simpa using congrArg Q.symm h0)) _ _
    have hH_symm : ∀ u v : E (m + 1), ⟪fderiv ℝ (∇ ψQ) w u, v⟫ = ⟪u, fderiv ℝ (∇ ψQ) w v⟫ := fun u v => by
      rw [TauCeti.fderiv_gradient, TauCeti.inner_hessianOperator_left, real_inner_comm _ u,
        TauCeti.inner_hessianOperator_left]
      exact (hψQ_cd.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hw_ne)).isSymmSndFDerivAt
        (by norm_num) u v
    rw [hcoord, ← hb0k]
    change ⟪b0 k, bcdPseudoInv hQ w (fderiv ℝ (∇ ψQ) w (b0 k))⟫ = _
    rw [← hBw_symm, hH_symm, real_inner_comm]
  have hdrift_eq : ⟪bcdPseudoInv hQ w (∇ hQ w), ∇ ψQ w⟫ =
      fderiv ℝ ψ_c y (fderiv ℝ (bcdPhi m) w (bcdPseudoInv hQ w (∇ hQ w))) := by
    have hdiff : DifferentiableAt ℝ ψQ w :=
      (hψQ_cd.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hw_ne)).differentiableAt (by norm_num)
    have hev : ψQ =ᶠ[𝓝 w] fun z => ψ_c (bcdPhi m z) :=
      Filter.eventually_of_mem ((isOpen_Hpos m).mem_nhds (gnomonicSphere_mem_Hpos y)) fun z hz =>
        bcdPhi_eq_of_hom hψQ_hom hz
    have hfd : fderiv ℝ ψQ w = (fderiv ℝ ψ_c y).comp (fderiv ℝ (bcdPhi m) w) := by
      rw [hev.fderiv_eq]
      have h1 := ((hψc_cd.differentiable (by norm_num) (bcdPhi m w)).hasFDerivAt.comp w
        (((contDiffOn_bcdPhi m).contDiffAt ((isOpen_Hpos m).mem_nhds (gnomonicSphere_mem_Hpos y))).differentiableAt
          (by simp)).hasFDerivAt).fderiv
      rwa [bcdPhi_gnomonicSphere y] at h1
    rw [real_inner_comm, ← toDual_apply_apply, ← hdiff.hasGradientAt.hasFDerivAt.fderiv, hfd]
    rfl
  have hbilin : ∀ v₁ v₂ : E m,
      fderiv ℝ (fderiv ℝ ψ_c) y v₁ v₂ =
        ∑ i : Fin m, ∑ j : Fin m, v₁ i * v₂ j *
          fderiv ℝ (fderiv ℝ ψ_c) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := fun v₁ v₂ => by
    have hv1 : v₁ = ∑ i : Fin m, v₁ i • EuclideanSpace.single i (1 : ℝ) := by
      ext i; rw [ofLp_sum_apply]; simp
    have hv2 : v₂ = ∑ j : Fin m, v₂ j • EuclideanSpace.single j (1 : ℝ) := by
      ext j; rw [ofLp_sum_apply]; simp
    conv_lhs => rw [hv1]; rw [map_sum]
    rw [FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]
    change v₁ i * ((fderiv ℝ (fderiv ℝ ψ_c) y (EuclideanSpace.single i 1)) v₂) = _
    conv_lhs => rw [hv2]
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul]; ring
  change α * hQ w * LinearMap.trace ℝ (E (m + 1)) ((bcdPseudoInv hQ w).comp (fderiv ℝ (∇ ψQ) w).toLinearMap) +
    β * ⟪bcdPseudoInv hQ w (∇ hQ w), ∇ ψQ w⟫ = _
  rw [htr_eq, hdrift_eq]
  have hsum_c2 : ∑ k : Fin (m + 1), ⟪fderiv ℝ (∇ ψQ) w (bcdPseudoInv hQ w (b0 k)), b0 k⟫ =
      ∑ k : Fin (m + 1),
        ((∑ i : Fin m, ∑ j : Fin m,
          (fderiv ℝ (bcdPhi m) w (bcdPseudoInv hQ w (b0 k))) i * (fderiv ℝ (bcdPhi m) w (b0 k)) j *
            fderiv ℝ (fderiv ℝ ψ_c) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
         fderiv ℝ ψ_c y (fderiv ℝ (fderiv ℝ (bcdPhi m)) w (bcdPseudoInv hQ w (b0 k)) (b0 k))) :=
    Finset.sum_congr rfl fun k _ => by rw [bcdPhi_chain2 hψQ_cd hψQ_hom y, hbilin]
  rw [hsum_c2, Finset.sum_add_distrib, mul_add]
  dsimp only [bcdChartB, bcdChartA]
  rw [map_add, map_smul, map_smul, map_sum, smul_eq_mul, smul_eq_mul]
  have hmain : α * hQ w * ∑ k : Fin (m + 1), ∑ i : Fin m, ∑ j : Fin m,
      (fderiv ℝ (bcdPhi m) w (bcdPseudoInv hQ w (b0 k))) i * (fderiv ℝ (bcdPhi m) w (b0 k)) j *
        fderiv ℝ (fderiv ℝ ψ_c) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      ∑ i : Fin m, ∑ j : Fin m,
        (α * hQ w * ∑ k : Fin (m + 1),
          (fderiv ℝ (bcdPhi m) w (bcdPseudoInv hQ w (b0 k))) i * (fderiv ℝ (bcdPhi m) w (b0 k)) j) *
          fderiv ℝ (fderiv ℝ ψ_c) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => by ring
  simp only [Matrix.of_apply]
  linarith [hmain]

private lemma bcdChart_continuous {L : ConvexBody (E (m + 1))} (hL : L.IsC2Plus)
    (α β : ℝ) (Q : E (m + 1) ≃ₗᵢ[ℝ] E (m + 1)) :
    let hQ : E (m + 1) → ℝ := fun w => L.innerSupportFun (Q w)
    Continuous (bcdChartA α hQ) ∧ Continuous (bcdChartB α β hQ) := by
  intro hQ
  let b0 := EuclideanSpace.basisFun (Fin (m + 1)) ℝ
  have hsph_cont : Continuous (fun y : E m => (gnomonicSphere y).1) :=
    ((continuous_norm.comp (contDiff_gnomonicLift m).continuous).inv₀
      fun y => (norm_gnomonicLift_pos y).ne').smul (contDiff_gnomonicLift m).continuous
  have hBw_mat_cont : Continuous (fun y : E m =>
      LinearMap.toMatrix b0.toBasis b0.toBasis (bcdPseudoInv hQ (gnomonicSphere y).1)) := by
    have h1 : Continuous (fun y : E m => bcdPseudoInvMat L.innerSupportFun (Q (gnomonicSphere y).1)) :=
      (continuousOn_bcdPseudoInvMat hL).comp_continuous (Q.continuous.comp hsph_cont) fun y h0 =>
        (norm_pos_iff.mp (by rw [mem_sphere_zero_iff_norm.mp (gnomonicSphere y).2]; exact one_pos))
          (by simpa using congrArg Q.symm h0)
    let M_Q := LinearMap.toMatrix b0.toBasis b0.toBasis Q.toLinearEquiv.toLinearMap
    let M_Qi := LinearMap.toMatrix b0.toBasis b0.toBasis Q.symm.toLinearEquiv.toLinearMap
    have heq : (fun y : E m => LinearMap.toMatrix b0.toBasis b0.toBasis (bcdPseudoInv hQ (gnomonicSphere y).1)) =
        fun y => M_Qi * bcdPseudoInvMat L.innerSupportFun (Q (gnomonicSphere y).1) * M_Q := funext fun y => by
      have hw_ne : (gnomonicSphere y).1 ≠ 0 :=
        norm_pos_iff.mp (by rw [mem_sphere_zero_iff_norm.mp (gnomonicSphere y).2]; exact one_pos)
      dsimp only [hQ]
      rw [bcdPseudoInv_comp_orth hL Q hw_ne, LinearMap.toMatrix_comp _ b0.toBasis,
        LinearMap.toMatrix_comp _ b0.toBasis, bcdPseudoInv, LinearMap.toMatrix_toLin, Matrix.mul_assoc]
    rw [heq]; exact (continuous_const.mul h1).mul continuous_const
  have hBw_apply_cont : ∀ v : E (m + 1), Continuous (fun y : E m => bcdPseudoInv hQ (gnomonicSphere y).1 v) := fun v => by
    have hfun : (fun y : E m => bcdPseudoInv hQ (gnomonicSphere y).1 v) = fun y =>
        ∑ i : Fin (m + 1), (∑ j : Fin (m + 1),
          LinearMap.toMatrix b0.toBasis b0.toBasis (bcdPseudoInv hQ (gnomonicSphere y).1) i j * v j) • b0 i := funext fun y => by
      have h1 : bcdPseudoInv hQ (gnomonicSphere y).1 v =
          Matrix.toLin b0.toBasis b0.toBasis (LinearMap.toMatrix b0.toBasis b0.toBasis (bcdPseudoInv hQ (gnomonicSphere y).1)) v := by
        rw [Matrix.toLin_toMatrix]
      rw [h1]; ext i
      dsimp only [b0]
      rw [toLin_basisFun_apply, ofLp_sum_apply]
      simp_rw [PiLp.smul_apply, smul_eq_mul, EuclideanSpace.basisFun_apply]
      simp
    rw [hfun]
    exact continuous_finset_sum' Finset.univ _ fun i _ =>
      (continuous_finset_sum' Finset.univ _ fun j _ =>
        ((continuous_apply_apply i j).comp hBw_mat_cont).mul continuous_const).smul continuous_const
  have hfdΦ_cont : Continuous (fun y : E m => fderiv ℝ (bcdPhi m) (gnomonicSphere y).1) :=
    ((contDiffOn_bcdPhi m).continuousOn_fderiv_of_isOpen (isOpen_Hpos m) (by simp)).comp_continuous
      hsph_cont gnomonicSphere_mem_Hpos
  have hfd2Φ_cont : Continuous (fun y : E m => fderiv ℝ (fderiv ℝ (bcdPhi m)) (gnomonicSphere y).1) :=
    (((contDiffOn_bcdPhi m).fderiv_of_isOpen (isOpen_Hpos m) (m := 1) (by simp)).continuousOn_fderiv_of_isOpen
      (isOpen_Hpos m) le_rfl).comp_continuous hsph_cont gnomonicSphere_mem_Hpos
  have hhQ_cont : Continuous (fun y : E m => hQ (gnomonicSphere y).1) :=
    (ConvexBody.isC2Plus_iff.mp hL).1.continuousOn.comp_continuous (Q.continuous.comp hsph_cont) fun y h0 =>
      (norm_pos_iff.mp (by rw [mem_sphere_zero_iff_norm.mp (gnomonicSphere y).2]; exact one_pos))
        (by simpa using congrArg Q.symm h0)
  have ha_cont : Continuous (bcdChartA α hQ) :=
    continuous_pi_iff.mpr fun i => continuous_pi_iff.mpr fun j =>
      (continuous_const.mul hhQ_cont).mul <| continuous_finset_sum' Finset.univ _ fun k _ =>
        ((PiLp.continuous_apply 2 _ i).comp (hfdΦ_cont.clm_apply (hBw_apply_cont (b0 k)))).mul
          ((PiLp.continuous_apply 2 _ j).comp (hfdΦ_cont.clm_apply continuous_const))
  have hb_cont : Continuous (bcdChartB α β hQ) := by
    have h1 : Continuous (fun y : E m => (α * hQ (gnomonicSphere y).1) •
        ∑ k : Fin (m + 1), fderiv ℝ (fderiv ℝ (bcdPhi m)) (gnomonicSphere y).1
          (bcdPseudoInv hQ (gnomonicSphere y).1 (b0 k)) (b0 k)) :=
      (continuous_const.mul hhQ_cont).smul <| continuous_finset_sum' Finset.univ _ fun k _ =>
        (hfd2Φ_cont.clm_apply (hBw_apply_cont (b0 k))).clm_apply continuous_const
    have hgrad_hQ_cont : Continuous (fun y : E m => ∇ hQ (gnomonicSphere y).1) := by
      have hhQ_cd2 : ContDiffOn ℝ 2 hQ ({0}ᶜ : Set (E (m + 1))) :=
        (ConvexBody.isC2Plus_iff.mp hL).1.comp (Q.toContinuousLinearMap.contDiff.contDiffOn (s := ({0}ᶜ : Set (E (m + 1)))))
          fun w hw h0 => hw (by simpa using congrArg Q.symm h0)
      have hcd1 : ContDiffOn ℝ 1 (∇ hQ) ({0}ᶜ : Set (E (m + 1))) :=
        (toDual ℝ (E (m + 1))).symm.contDiff.comp_contDiffOn
          (hhQ_cd2.fderiv_of_isOpen isClosed_singleton.isOpen_compl le_rfl)
      exact hcd1.continuousOn.comp_continuous hsph_cont fun y =>
        norm_pos_iff.mp (by rw [mem_sphere_zero_iff_norm.mp (gnomonicSphere y).2]; exact one_pos)
    have hBw_grad_cont : Continuous (fun y : E m => bcdPseudoInv hQ (gnomonicSphere y).1 (∇ hQ (gnomonicSphere y).1)) := by
      have hfun : (fun y : E m => bcdPseudoInv hQ (gnomonicSphere y).1 (∇ hQ (gnomonicSphere y).1)) =
          fun y => ∑ k : Fin (m + 1), (∇ hQ (gnomonicSphere y).1 k) • bcdPseudoInv hQ (gnomonicSphere y).1 (b0 k) :=
        funext fun y => by
          have hv : ∇ hQ (gnomonicSphere y).1 = ∑ k : Fin (m + 1), (∇ hQ (gnomonicSphere y).1 k) • b0 k := by
            ext i; rw [ofLp_sum_apply]; simp [b0]
          conv_lhs => rw [hv, map_sum]
          exact Finset.sum_congr rfl fun k _ => map_smul _ _ _
      rw [hfun]
      exact continuous_finset_sum' Finset.univ _ fun k _ =>
        ((PiLp.continuous_apply 2 _ k).comp hgrad_hQ_cont).smul (hBw_apply_cont (b0 k))
    exact h1.add ((hfdΦ_cont.clm_apply hBw_grad_cont).const_smul β)
  exact ⟨ha_cont, hb_cont⟩

private lemma bcdChart_pd {L : ConvexBody (E (m + 1))}
    (hL_int : HasOriginInInterior L) (hL : L.IsC2Plus)
    {α : ℝ} (hα : 0 < α) (Q : E (m + 1) ≃ₗᵢ[ℝ] E (m + 1))
    (y : E m) {ξ : E m} (hξ : ξ ≠ 0) :
    0 < (bcdChartA α (fun w => L.innerSupportFun (Q w)) y).toQuadraticForm' ξ := by
  let hQ : E (m + 1) → ℝ := fun w => L.innerSupportFun (Q w)
  let b0 := EuclideanSpace.basisFun (Fin (m + 1)) ℝ
  set w := (gnomonicSphere y).1
  have hw_ne : w ≠ 0 := norm_pos_iff.mp (by rw [mem_sphere_zero_iff_norm.mp (gnomonicSphere y).2]; exact one_pos)
  have hQw_ne : Q w ≠ 0 := fun h0 => hw_ne (by simpa using congrArg Q.symm h0)
  let v_ξ : E (m + 1) := gnomonicEmbed m ξ - ⟪ξ, y⟫ • northPoleVec m
  have hv_orth : ⟪w, v_ξ⟫ = 0 := by
    dsimp only [w, gnomonicSphere, v_ξ]
    rw [real_inner_smul_left, inner_sub_right, gnomonicLift, inner_add_left, inner_add_left,
      (gnomonicEmbed m).inner_map_map, real_inner_comm _ (northPoleVec m), inner_gnomonicEmbed_northPoleVec,
      add_zero, real_inner_smul_right, real_inner_smul_right, inner_gnomonicEmbed_northPoleVec,
      real_inner_self_eq_norm_sq, norm_northPoleVec, one_pow, mul_one, mul_zero, zero_add,
      real_inner_comm y ξ, sub_self, mul_zero]
  have hv_ne : v_ξ ≠ 0 := fun h0 => hξ (by
    have h := congrArg (gnomonicProj m) h0
    have hnp : gnomonicProj m (northPoleVec m) = 0 := by
      ext k; change (northPoleVec m) k.castSucc = 0
      exact Pi.single_eq_of_ne (Fin.castSucc_ne_last k) 1
    rw [map_sub, map_smul, gnomonicProj_gnomonicEmbed, hnp, smul_zero, sub_zero, map_zero] at h
    exact h)
  have hadj_DΦ : ∀ u : E (m + 1), ⟪fderiv ℝ (bcdPhi m) w u, ξ⟫ = ‖gnomonicLift y‖ * ⟪u, v_ξ⟫ := fun u => by
    rw [fderiv_bcdPhi_gnomonicSphere y u, real_inner_smul_left, inner_sub_left, real_inner_smul_left]
    dsimp only [v_ξ]
    have hu_np : ⟪u, northPoleVec m⟫ = u (Fin.last m) := by
      rw [northPoleVec, EuclideanSpace.inner_single_right]; simp
    rw [inner_sub_right, real_inner_smul_right, inner_gnomonicEmbed_right, hu_np, real_inner_comm ξ y]
    ring
  have hquad_eq : (bcdChartA α hQ y).toQuadraticForm' ξ =
      α * hQ w * ‖gnomonicLift y‖ ^ 2 * ⟪bcdPseudoInv hQ w v_ξ, v_ξ⟫ := by
    rw [Matrix.toQuadraticForm'_apply, dotProduct]
    simp only [Matrix.mulVec, dotProduct, bcdChartA, Matrix.of_apply]
    calc ∑ i : Fin m, ξ i * ∑ j : Fin m,
            (α * hQ w * ∑ k : Fin (m + 1), (fderiv ℝ (bcdPhi m) w (bcdPseudoInv hQ w (b0 k))) i *
              (fderiv ℝ (bcdPhi m) w (b0 k)) j) * ξ j
        = α * hQ w * ∑ k : Fin (m + 1),
            ⟪fderiv ℝ (bcdPhi m) w (bcdPseudoInv hQ w (b0 k)), ξ⟫ * ⟪fderiv ℝ (bcdPhi m) w (b0 k), ξ⟫ := by
            have hswap : ∀ k : Fin (m + 1),
                ⟪fderiv ℝ (bcdPhi m) w (bcdPseudoInv hQ w (b0 k)), ξ⟫ * ⟪fderiv ℝ (bcdPhi m) w (b0 k), ξ⟫ =
                  ∑ i : Fin m, ∑ j : Fin m,
                    ξ i * ((fderiv ℝ (bcdPhi m) w (bcdPseudoInv hQ w (b0 k))) i *
                      (fderiv ℝ (bcdPhi m) w (b0 k)) j * ξ j) := fun k => by
              rw [PiLp.inner_apply, PiLp.inner_apply, Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              simp only [RCLike.inner_apply, conj_trivial]; ring
            simp_rw [hswap, Finset.mul_sum]
            conv_rhs => rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            conv_rhs => rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by ring
      _ = α * hQ w * ‖gnomonicLift y‖ ^ 2 * ∑ k : Fin (m + 1), ⟪bcdPseudoInv hQ w (b0 k), v_ξ⟫ * ⟪b0 k, v_ξ⟫ := by
            simp_rw [hadj_DΦ]
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by ring
      _ = α * hQ w * ‖gnomonicLift y‖ ^ 2 * ⟪bcdPseudoInv hQ w v_ξ, v_ξ⟫ := by
            congr 1
            have hv_exp : v_ξ = ∑ k : Fin (m + 1), ⟪b0 k, v_ξ⟫ • b0 k := by
              ext j; rw [ofLp_sum_apply]; simp [b0]
            have hlin : ⟪bcdPseudoInv hQ w v_ξ, v_ξ⟫ =
                ∑ k : Fin (m + 1), ⟪b0 k, v_ξ⟫ * ⟪bcdPseudoInv hQ w (b0 k), v_ξ⟫ := by
              conv_lhs => rw [show ⟪bcdPseudoInv hQ w v_ξ, v_ξ⟫ =
                ⟪bcdPseudoInv hQ w (∑ k : Fin (m + 1), ⟪b0 k, v_ξ⟫ • b0 k), v_ξ⟫ by rw [← hv_exp]]
              rw [map_sum, sum_inner]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [map_smul, real_inner_smul_left]
            rw [hlin]
            exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  rw [hquad_eq]
  have hhQ_pos : 0 < hQ w := by
    let u_sph : Sphere (m + 1) := ⟨Q w, by
      rw [mem_sphere_zero_iff_norm, Q.norm_map]
      exact mem_sphere_zero_iff_norm.mp (gnomonicSphere y).2⟩
    change 0 < L.innerSupportFun u_sph.1
    rw [← supportFn_eq_innerSupportFun]
    exact supportOnSphere_pos_of_hasOriginInInterior hL_int u_sph
  have hB_pos : 0 < ⟪bcdPseudoInv hQ w v_ξ, v_ξ⟫ := by
    dsimp only [hQ]; rw [bcdPseudoInv_comp_orth hL Q hw_ne]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    change 0 < ⟪Q.symm (bcdPseudoInv L.innerSupportFun (Q w) (Q v_ξ)), v_ξ⟫
    rw [← Q.inner_map_map, Q.apply_symm_apply]
    exact bcdPseudoInv_pos_of_orth hL hQw_ne
      (fun h0 => hv_ne (by simpa using congrArg Q.symm h0))
      (by rw [Q.inner_map_map]; exact hv_orth)
  exact mul_pos (mul_pos (mul_pos hα hhQ_pos) (sq_pos_of_pos (norm_gnomonicLift_pos y))) hB_pos

set_option maxHeartbeats 400000 in
/-- **Local strong maximum principle for `bcdOp`** in a gnomonic chart: if `ψ` is `C²` and
`0`-homogeneous on `{0}ᶜ`, `0 ≤ bcdOp α β h_L ψ (Q (gnomonicSphere y).1)` on `ball 0 R`, and
`y ↦ ψ (Q (gnomonicLift y))` attains its maximum over `ball 0 R` at `0`, then it is constant
on `ball 0 R`. -/
theorem eqOn_const_of_bcdOp_nonneg_of_isMaxOn_ball {L : ConvexBody (E (m + 1))}
    (hL_int : HasOriginInInterior L) (hL : L.IsC2Plus)
    {α β R : ℝ} (hα : 0 < α) (hR : 0 < R)
    {ψ : E (m + 1) → ℝ} (hψ_cd : ContDiffOn ℝ 2 ψ ({0}ᶜ : Set (E (m + 1))))
    (hψ_hom : ∀ z (t : ℝ), 0 < t → ψ (t • z) = ψ z)
    (Q : E (m + 1) ≃ₗᵢ[ℝ] E (m + 1))
    (hOp : ∀ y ∈ Metric.ball (0 : E m) R,
      0 ≤ bcdOp α β L.innerSupportFun ψ (Q (gnomonicSphere y).1))
    (hmax : IsMaxOn (fun y : E m => ψ (Q (gnomonicLift y))) (Metric.ball (0 : E m) R) 0) :
    EqOn (fun y : E m => ψ (Q (gnomonicLift y)))
      (Function.const _ (ψ (Q (gnomonicLift 0)))) (Metric.ball (0 : E m) R) := by
  let ψ_c : E m → ℝ := fun y => ψ (Q (gnomonicLift y))
  let hQ : E (m + 1) → ℝ := fun w => L.innerSupportFun (Q w)
  have hψc_cd : ContDiff ℝ 2 ψ_c := by
    rw [← contDiffOn_univ]
    have hψQ_cd : ContDiffOn ℝ 2 (fun w => ψ (Q w)) ({0}ᶜ : Set (E (m + 1))) :=
      hψ_cd.comp (Q.toContinuousLinearMap.contDiff.contDiffOn (s := ({0}ᶜ : Set (E (m + 1)))))
        fun w hw h0 => hw (by simpa using congrArg Q.symm h0)
    exact hψQ_cd.comp ((contDiff_gnomonicLift m).of_le (by simp)).contDiffOn fun y _ => gnomonicLift_ne_zero y
  obtain ⟨ha_cont, hb_cont⟩ := bcdChart_continuous hL α β Q
  have ha_loc_ell : ∀ x ∈ Metric.ball (0 : E m) R, ∃ lam > 0, ∀ᶠ z in 𝓝 x,
      ∀ ξ : E m, lam * ‖ξ‖ ^ 2 ≤ (bcdChartA α hQ z).toQuadraticForm' ξ := fun x _ => by
    by_cases hm0 : m = 0
    · subst hm0; exact ⟨1, one_pos, Eventually.of_forall fun z ξ => by
        have h0 : ξ = 0 := Subsingleton.elim ξ 0; subst h0
        simp [Matrix.toQuadraticForm'_apply, dotProduct]⟩
    · have hq_cont : Continuous (fun p : E m × E m => (bcdChartA α hQ p.1).toQuadraticForm' p.2) := by
        have hfun : (fun p : E m × E m => (bcdChartA α hQ p.1).toQuadraticForm' p.2) =
            fun p => ∑ i : Fin m, ∑ j : Fin m, p.2 i * (bcdChartA α hQ p.1 i j * p.2 j) := funext fun p => by
          simp only [Matrix.toQuadraticForm'_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
        rw [hfun]
        exact continuous_finset_sum' Finset.univ _ fun i _ => continuous_finset_sum' Finset.univ _ fun j _ =>
          ((PiLp.continuous_apply 2 _ i).comp continuous_snd).mul
            (((continuous_apply_apply i j).comp (ha_cont.comp continuous_fst)).mul
              ((PiLp.continuous_apply 2 _ j).comp continuous_snd))
      have hS_ne : (Metric.sphere (0 : E m) 1).Nonempty :=
        ⟨EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero hm0⟩ 1, by simp⟩
      obtain ⟨ξ₀, hξ₀, hmin⟩ := (isCompact_sphere (0 : E m) 1).exists_isMinOn hS_ne
        (hq_cont.comp ((continuous_const (y := x)).prodMk continuous_id)).continuousOn
      set lam0 := (bcdChartA α hQ x).toQuadraticForm' ξ₀
      have hlam0_pos : 0 < lam0 := bcdChart_pd hL_int hL hα Q x (fun h0 => by
        rw [mem_sphere_zero_iff_norm, h0, norm_zero] at hξ₀; norm_num at hξ₀)
      have hopen : IsOpen {p : E m × E m | lam0 / 2 < (bcdChartA α hQ p.1).toQuadraticForm' p.2} :=
        isOpen_lt continuous_const hq_cont
      have hsub : {x} ×ˢ Metric.sphere (0 : E m) 1 ⊆
          {p : E m × E m | lam0 / 2 < (bcdChartA α hQ p.1).toQuadraticForm' p.2} := by
        rintro ⟨z, ξ⟩ ⟨hz, hξ⟩
        simp only [Set.mem_singleton_iff] at hz
        change lam0 / 2 < (bcdChartA α hQ z).toQuadraticForm' ξ
        rw [hz]
        have hle : lam0 ≤ (bcdChartA α hQ x).toQuadraticForm' ξ := hmin hξ
        linarith
      obtain ⟨U, V, hUo, _, hxU, hSV, hUV⟩ := generalized_tube_lemma isCompact_singleton
        (isCompact_sphere (0 : E m) 1) hopen hsub
      refine ⟨lam0 / 2, half_pos hlam0_pos,
        Filter.eventually_of_mem (hUo.mem_nhds (hxU rfl)) fun z hz ξ => ?_⟩
      by_cases hξ : ξ = 0
      · subst hξ; simp [Matrix.toQuadraticForm'_apply, dotProduct]
      · have hξn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
        set e : E m := ‖ξ‖⁻¹ • ξ
        have heS : e ∈ Metric.sphere (0 : E m) 1 := by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hξn.le),
            inv_mul_cancel₀ hξn.ne']
        have hgt : lam0 / 2 < (bcdChartA α hQ z).toQuadraticForm' e := by
          have hmem := hUV (Set.mk_mem_prod hz (hSV heS))
          exact hmem
        have hsc : (bcdChartA α hQ z).toQuadraticForm' e = (‖ξ‖⁻¹) ^ 2 * (bcdChartA α hQ z).toQuadraticForm' ξ := by
          simp only [Matrix.toQuadraticForm'_apply, dotProduct, Matrix.mulVec, Finset.mul_sum, e,
            PiLp.smul_apply, smul_eq_mul]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        rw [hsc] at hgt
        have h1 := mul_le_mul_of_nonneg_right hgt.le (sq_nonneg ‖ξ‖)
        have h2 : (‖ξ‖⁻¹) ^ 2 * (bcdChartA α hQ z).toQuadraticForm' ξ * ‖ξ‖ ^ 2 =
            (bcdChartA α hQ z).toQuadraticForm' ξ := by
          field_simp [hξn.ne']
        linarith
  refine TauCeti.PDE.eqOn_const_of_sum_mul_fderiv_fderiv_add_fderiv_nonneg_of_isMaxOn
    isOpen_ball (mem_ball_self hR) (convex_ball (0 : E m) R).isPreconnected
    (fun y _ => hψc_cd.contDiffAt) ha_loc_ell
    (fun x _ => by
      have htr_c : Continuous (fun z : E m => (bcdChartA α hQ z).trace) :=
        continuous_finset_sum' Finset.univ _ fun i _ => (continuous_apply_apply i i).comp ha_cont
      exact htr_c.continuousAt.isBoundedUnder_le)
    (fun x _ => (continuous_norm.comp hb_cont).continuousAt.isBoundedUnder_le)
    (fun y hy => by rw [← bcdChart_op_eq hL α β hψ_cd hψ_hom Q y]; exact hOp y hy) hmax

/-- **Global strong maximum principle for `bcdOp` on `𝕊^m` (`1 ≤ m`)**: if `ψ` is `C²` and
`0`-homogeneous on `{0}ᶜ` and `0 ≤ bcdOp α β h_L ψ x` for all `x ∈ 𝕊^m`, then `ψ` is constant
on `𝕊^m`. -/
theorem eq_const_of_bcdOp_nonneg {m : ℕ} (hm : 1 ≤ m) {L : ConvexBody (E (m + 1))}
    (hL_int : HasOriginInInterior L) (hL : L.IsC2Plus)
    {α β : ℝ} (hα : 0 < α)
    {ψ : E (m + 1) → ℝ} (hψ_cd : ContDiffOn ℝ 2 ψ ({0}ᶜ : Set (E (m + 1))))
    (hψ_hom : ∀ z (t : ℝ), 0 < t → ψ (t • z) = ψ z)
    (hOp : ∀ x : Sphere (m + 1), 0 ≤ bcdOp α β L.innerSupportFun ψ x.1) :
    ∃ C : ℝ, ∀ x : Sphere (m + 1), ψ x.1 = C := by
  have : CompactSpace (Sphere (m + 1)) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E (m + 1)) 1)
  have hψ_cont : Continuous (fun x : Sphere (m + 1) => ψ x.1) :=
    hψ_cd.continuousOn.comp_continuous continuous_subtypeVal fun x =>
      norm_pos_iff.mp (by rw [mem_sphere_zero_iff_norm.mp x.2]; exact one_pos)
  have hne : (Set.univ : Set (Sphere (m + 1))).Nonempty :=
    ⟨⟨northPoleVec m, by simp [northPoleVec]⟩, mem_univ _⟩
  obtain ⟨x_max, _, hx_max⟩ := isCompact_univ.exists_isMaxOn hne hψ_cont.continuousOn
  set M := ψ x_max.1
  let S : Set (Sphere (m + 1)) := {x | ψ x.1 = M}
  have hS_closed : IsClosed S := isClosed_eq hψ_cont continuous_const
  have hS_open : IsOpen S := by
    rw [Metric.isOpen_iff]
    intro x₀ hx₀
    obtain ⟨Q, hQ⟩ := exists_orth_map_northPole (mem_sphere_zero_iff_norm.mp x₀.2)
    have hmax_chart : IsMaxOn (fun y : E m => ψ (Q (gnomonicLift y))) (Metric.ball (0 : E m) 1) 0 := by
      intro y _
      have h1 : ψ (Q (gnomonicLift y)) = ψ (Q (gnomonicSphere y).1) := by
        have hlift : Q (gnomonicLift y) = ‖gnomonicLift y‖ • Q (gnomonicSphere y).1 := by
          rw [← map_smul]; congr 1
          change gnomonicLift y = ‖gnomonicLift y‖ • (‖gnomonicLift y‖⁻¹ • gnomonicLift y)
          rw [smul_smul, mul_inv_cancel₀ (norm_gnomonicLift_pos y).ne', one_smul]
        rw [hlift]; exact hψ_hom _ _ (norm_gnomonicLift_pos y)
      have h0 : ψ (Q (gnomonicLift 0)) = M := by
        rw [gnomonicLift, map_zero, zero_add, hQ]; exact hx₀
      change ψ (Q (gnomonicLift y)) ≤ ψ (Q (gnomonicLift 0))
      rw [h1, h0]
      exact hx_max (mem_univ (sphereHomeomorphOfLinearIsometryEquiv Q (gnomonicSphere y)))
    have hconst_ball := eqOn_const_of_bcdOp_nonneg_of_isMaxOn_ball hL_int hL hα one_pos hψ_cd hψ_hom Q
      (fun y _ => hOp (sphereHomeomorphOfLinearIsometryEquiv Q (gnomonicSphere y))) hmax_chart
    refine ⟨1 / 4, by norm_num, fun w hw => ?_⟩
    set w' : Sphere (m + 1) := sphereHomeomorphOfLinearIsometryEquiv Q.symm w
    have hdist : ‖w'.1 - northPoleVec m‖ < 1 / 4 := by
      have h1 : dist w x₀ < 1 / 4 := Metric.mem_ball.mp hw
      change ‖w.1 - x₀.1‖ < 1 / 4 at h1
      have h2 : w'.1 - northPoleVec m = Q.symm (w.1 - x₀.1) := by
        rw [map_sub, show Q.symm x₀.1 = northPoleVec m from by rw [← hQ, Q.symm_apply_apply]]; rfl
      rw [h2, Q.symm.norm_map]; exact h1
    have hlast_ge : (3 / 4 : ℝ) < w'.1 (Fin.last m) := by
      have h1 := PiLp.norm_apply_le (w'.1 - northPoleVec m) (Fin.last m)
      have h2 : |w'.1 (Fin.last m) - 1| < 1 / 4 := by
        simpa [Real.norm_eq_abs, northPoleVec] using h1.trans_lt hdist
      linarith [(abs_lt.mp h2).1]
    have hw'_up : w' ∈ upperHemisphere m := by change 0 < w'.1 (Fin.last m); linarith
    set y := gnomonicSphereInv w'
    have hy_ball : y ∈ Metric.ball (0 : E m) 1 := by
      rw [mem_ball_zero_iff]
      dsimp only [y, gnomonicSphereInv]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith))]
      have hproj_lt : ‖gnomonicProj m w'.1‖ < 1 / 4 := by
        have heq : gnomonicProj m w'.1 = gnomonicProj m (w'.1 - northPoleVec m) := by
          ext j; simp [gnomonicProj, Fin.init, northPoleVec]
        rw [heq]
        have hle : ‖gnomonicProj m (w'.1 - northPoleVec m)‖ ≤ ‖w'.1 - northPoleVec m‖ := by
          rw [← (gnomonicEmbed m).norm_map]
          have hsq : ‖gnomonicEmbed m (gnomonicProj m (w'.1 - northPoleVec m))‖ ^ 2 ≤
              ‖w'.1 - northPoleVec m‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc,
              Fin.sum_univ_castSucc]
            have hs : ∑ i : Fin m, ‖gnomonicEmbed m (gnomonicProj m (w'.1 - northPoleVec m)) i.castSucc‖ ^ 2 =
                ∑ i : Fin m, ‖(w'.1 - northPoleVec m) i.castSucc‖ ^ 2 :=
              Finset.sum_congr rfl fun i _ => by simp [gnomonicProj, Fin.init]
            rw [hs, gnomonicEmbed_apply_last, norm_zero, zero_pow two_ne_zero, add_zero]
            exact le_add_of_nonneg_right (sq_nonneg _)
          nlinarith [norm_nonneg (gnomonicEmbed m (gnomonicProj m (w'.1 - northPoleVec m))),
            norm_nonneg (w'.1 - northPoleVec m)]
        exact hle.trans_lt hdist
      have hinv_le : (w'.1 (Fin.last m))⁻¹ < 4 / 3 := by
        rw [inv_lt_iff_one_lt_mul₀ (by linarith)]; linarith
      nlinarith [norm_nonneg (gnomonicProj m w'.1)]
    have hw_eq : Q (gnomonicSphere y).1 = w.1 := by
      rw [gnomonicSphere_gnomonicSphereInv hw'_up]; exact Q.apply_symm_apply w.1
    have h1 := hconst_ball hy_ball
    change ψ (Q (gnomonicLift y)) = ψ (Q (gnomonicLift 0)) at h1
    have h2 : ψ (Q (gnomonicLift y)) = ψ w.1 := by
      have hlift : Q (gnomonicLift y) = ‖gnomonicLift y‖ • w.1 := by
        rw [← hw_eq, ← map_smul]; congr 1
        change gnomonicLift y = ‖gnomonicLift y‖ • (‖gnomonicLift y‖⁻¹ • gnomonicLift y)
        rw [smul_smul, mul_inv_cancel₀ (norm_gnomonicLift_pos y).ne', one_smul]
      rw [hlift]; exact hψ_hom _ _ (norm_gnomonicLift_pos y)
    have h3 : ψ (Q (gnomonicLift 0)) = M := by
      rw [gnomonicLift, map_zero, zero_add, hQ]; exact hx₀
    change ψ w.1 = M; linarith
  -- Connectedness of `Sphere (m + 1)` (`1 ≤ m`) forces `S = univ`!
  have hconn : IsConnected (Metric.sphere (0 : E (m + 1)) 1) :=
    isConnected_sphere (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      exact_mod_cast (by omega : 1 < m + 1)) (0 : E (m + 1)) zero_le_one
  have : ConnectedSpace (Sphere (m + 1)) :=
    Subtype.connectedSpace hconn
  have hS_univ : S = Set.univ :=
    IsClopen.eq_univ ⟨hS_closed, hS_open⟩ ⟨x_max, rfl⟩
  exact ⟨M, fun x => show x ∈ S from hS_univ ▸ mem_univ x⟩

end BCDOperatorDef

/-! ### Section 3: Diagonalized Gnomonic Chart & 1st/2nd Derivatives of `log det D² u` at `0` -/

section DiagAndLogDet

variable {m : ℕ}

/-- At any `x ∈ 𝕊^m`, there is an orthogonal map `Q` with `Q (northPoleVec m) = x` such that the
Hessian `D² u_{L,Q}(0)` of the gnomonic support function is diagonal with positive entries `r i > 0`. -/
theorem exists_orth_diag_hessian {L : ConvexBody (E (m + 1))} (hL : L.IsC2Plus) (x : Sphere (m + 1)) :
    ∃ (Q : E (m + 1) ≃ₗᵢ[ℝ] E (m + 1)) (r : Fin m → ℝ),
      Q (northPoleVec m) = x.1 ∧
      (∀ i : Fin m, 0 < r i) ∧
      ∀ i : Fin m,
        fderiv ℝ (∇ (gnomonicSupportFn L Q)) 0 (EuclideanSpace.single i 1) =
          r i • EuclideanSpace.single i 1 := by
  obtain ⟨Q₀, hQ₀⟩ := exists_orth_map_northPole (mem_sphere_zero_iff_norm.mp x.2)
  let u₀ := gnomonicSupportFn L Q₀
  have hu₀_eq : u₀ = fun y => L.innerSupportFun (Q₀ (gnomonicLift y)) := funext fun y => by
    dsimp only [u₀, gnomonicSupportFn]; exact supportFn_eq_innerSupportFun L _
  have hu₀_cd2 : ContDiff ℝ 2 u₀ := by
    rw [hu₀_eq, ← contDiffOn_univ]
    exact (ConvexBody.isC2Plus_iff.mp hL).1.comp (Q₀.toContinuousLinearMap.contDiff.comp (contDiff_gnomonicLift m) |>.of_le (by simp)).contDiffOn
      fun y _ h0 => gnomonicLift_ne_zero y (by simpa using congrArg Q₀.symm h0)
  let A : E m →L[ℝ] E m := fderiv ℝ (∇ u₀) 0
  have hA_symm : ∀ v w : E m, ⟪A v, w⟫ = ⟪v, A w⟫ := fun v w => by
    dsimp only [A]
    rw [TauCeti.fderiv_gradient, TauCeti.inner_hessianOperator_left, real_inner_comm _ v,
      TauCeti.inner_hessianOperator_left]
    exact (hu₀_cd2.contDiffAt).isSymmSndFDerivAt (by norm_num) v w
  have hA_pd : ∀ v : E m, v ≠ 0 → 0 < ⟪A v, v⟫ := fun v hv => by
    have hgrad_u₀ : ∇ u₀ = fun y => gnomonicProj m (Q₀.symm (∇ L.innerSupportFun (Q₀ (gnomonicLift y)))) := by
      funext y
      have hne : Q₀ (gnomonicLift y) ≠ 0 := fun h0 => gnomonicLift_ne_zero y (by simpa using congrArg Q₀.symm h0)
      have hdiff := ((ConvexBody.isC2Plus_iff.mp hL).1.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hne)).differentiableAt (by norm_num)
      have hfd : HasFDerivAt u₀ ((fderiv ℝ L.innerSupportFun (Q₀ (gnomonicLift y))).comp
          (Q₀.toContinuousLinearMap.comp (gnomonicEmbed m).toContinuousLinearMap)) y := by
        rw [hu₀_eq]
        exact hdiff.hasFDerivAt.comp y (Q₀.toContinuousLinearMap.hasFDerivAt.comp y (hasFDerivAt_gnomonicLift y))
      have hgr : HasGradientAt u₀ (gnomonicProj m (Q₀.symm (∇ L.innerSupportFun (Q₀ (gnomonicLift y))))) y := by
        rw [hasGradientAt_iff_hasFDerivAt]
        convert hfd using 1; ext w
        simp only [toDual_apply_apply, ContinuousLinearMap.comp_apply,
          LinearIsometry.coe_toContinuousLinearMap, ← inner_gnomonicEmbed_right]
        rw [← Q₀.inner_map_map, Q₀.apply_symm_apply, hdiff.hasGradientAt.hasFDerivAt.fderiv]; rfl
      exact hgr.gradient
    have hgr_diff : DifferentiableAt ℝ (∇ L.innerSupportFun) x.1 := by
      have h1 : ContDiffOn ℝ 1 (∇ L.innerSupportFun) ({0}ᶜ : Set (E (m + 1))) :=
        (toDual ℝ (E (m + 1))).symm.contDiff.comp_contDiffOn
          ((ConvexBody.isC2Plus_iff.mp hL).1.fderiv_of_isOpen isClosed_singleton.isOpen_compl le_rfl)
      have hx_ne : x.1 ≠ 0 := norm_pos_iff.mp (by rw [mem_sphere_zero_iff_norm.mp x.2]; exact one_pos)
      exact (h1.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hx_ne)).differentiableAt one_ne_zero
    have hfd_A : A = (gnomonicProj m).toContinuousLinearMap.comp
        (Q₀.symm.toContinuousLinearMap.comp
          ((fderiv ℝ (∇ L.innerSupportFun) x.1).comp
            (Q₀.toContinuousLinearMap.comp (gnomonicEmbed m).toContinuousLinearMap))) := by
      dsimp only [A]; rw [hgrad_u₀]
      have hgr0 : HasFDerivAt (∇ L.innerSupportFun) (fderiv ℝ (∇ L.innerSupportFun) x.1)
          (Q₀ (gnomonicLift (0 : E m))) := by
        rw [gnomonicLift, map_zero, zero_add, hQ₀]; exact hgr_diff.hasFDerivAt
      exact ((gnomonicProj m).toContinuousLinearMap.hasFDerivAt.comp (0 : E m)
        (Q₀.symm.toContinuousLinearMap.hasFDerivAt.comp (0 : E m)
          (hgr0.comp (0 : E m)
            (Q₀.toContinuousLinearMap.hasFDerivAt.comp (0 : E m) (hasFDerivAt_gnomonicLift 0))))).fderiv
    rw [hfd_A]
    simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
      LinearIsometry.coe_toContinuousLinearMap, ← inner_gnomonicEmbed_right]
    rw [← Q₀.inner_map_map]
    change 0 < ⟪Q₀ (Q₀.symm (fderiv ℝ (∇ L.innerSupportFun) x.1 (Q₀ (gnomonicEmbed m v)))),
      Q₀ (gnomonicEmbed m v)⟫
    rw [Q₀.apply_symm_apply]
    have horth : Q₀ (gnomonicEmbed m v) ∈ (ℝ ∙ x.1)ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, ← hQ₀, Q₀.inner_map_map,
        real_inner_comm, inner_gnomonicEmbed_northPoleVec]
    exact (ConvexBody.isC2Plus_iff.mp hL).2 x ⟨Q₀ (gnomonicEmbed m v), horth⟩ fun h0 => hv <| by
      have h1 := congrArg (fun z => gnomonicProj m (Q₀.symm z)) (congrArg Subtype.val h0)
      simpa using h1
  -- Diagonalize `A` via `Matrix.IsHermitian.eigenvectorBasis`.
  let bm := EuclideanSpace.basisFun (Fin m) ℝ
  have hbm_eq : ∀ i : Fin m, bm i = EuclideanSpace.single i (1 : ℝ) := fun i =>
    EuclideanSpace.basisFun_apply (Fin m) ℝ i
  let matA : Matrix (Fin m) (Fin m) ℝ := LinearMap.toMatrix bm.toBasis bm.toBasis A.toLinearMap
  have hmatA_apply : ∀ i j, matA i j = ⟪bm i, A (bm j)⟫ := fun i j => by
    dsimp only [matA]
    rw [toMatrix_basisFun_apply, hbm_eq i, hbm_eq j, EuclideanSpace.inner_single_left,
      starRingEnd_apply, star_one, one_mul]; rfl
  have hmatA_herm : matA.IsHermitian := by
    ext i j; simp only [Matrix.conjTranspose_apply, star_trivial, hmatA_apply]
    rw [← hA_symm, real_inner_comm]
  let eb : OrthonormalBasis (Fin m) ℝ (E m) := hmatA_herm.eigenvectorBasis
  let r : Fin m → ℝ := hmatA_herm.eigenvalues
  have hA_eb : ∀ i : Fin m, A (eb i) = r i • eb i := fun i => by
    have hmv := hmatA_herm.mulVec_eigenvectorBasis i
    ext j
    have hj := congrFun hmv j
    have hAx : (A (eb i)) j = (matA *ᵥ (eb i).ofLp) j := by
      rw [Matrix.mulVec, dotProduct]
      have hc : (A (eb i)) j = ⟪bm j, A (eb i)⟫ := by
        rw [hbm_eq j, EuclideanSpace.inner_single_left, starRingEnd_apply, star_one, one_mul]
      rw [hc]; conv_lhs => rw [← bm.sum_repr' (eb i)]
      rw [map_sum, inner_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, real_inner_smul_right, hmatA_apply]
      have hk : ⟪bm k, eb i⟫ = (eb i).ofLp k := by
        rw [hbm_eq k, EuclideanSpace.inner_single_left, starRingEnd_apply, star_one, one_mul]
      rw [hk]; ring
    simpa [hAx, r, eb, Pi.smul_apply, smul_eq_mul] using hj
  have hr_pos : ∀ i : Fin m, 0 < r i := fun i => by
    have hne : eb i ≠ 0 := fun h0 => by
      have := eb.orthonormal.1 i; rw [h0, norm_zero] at this; norm_num at this
    have h := hA_pd (eb i) hne
    rw [hA_eb i, real_inner_smul_left, real_inner_self_eq_norm_sq, eb.orthonormal.1 i,
      one_pow, mul_one] at h
    exact h
  -- Build orthogonal `U_m : E m ≃ₗᵢ[ℝ] E m` sending `bm i ↦ eb i`, and lift it to `R : E (m+1) ≃ₗᵢ[ℝ] E (m+1)`.
  let Um : E m ≃ₗᵢ[ℝ] E m := bm.repr.trans eb.repr.symm
  have hUm_apply : ∀ i : Fin m, Um (EuclideanSpace.single i (1 : ℝ)) = eb i := fun i => by
    rw [← hbm_eq i]
    change eb.repr.symm (bm.repr (bm i)) = eb i
    rw [bm.repr_self, eb.repr_symm_single]
  have hproj_np : gnomonicProj m (northPoleVec m) = 0 := by
    ext k; change (northPoleVec m) k.castSucc = 0
    exact Pi.single_eq_of_ne (Fin.castSucc_ne_last k) 1
  let R : E (m + 1) ≃ₗᵢ[ℝ] E (m + 1) :=
    { toLinearEquiv :=
        { toFun := fun z => gnomonicEmbed m (Um (gnomonicProj m z)) + z (Fin.last m) • northPoleVec m
          invFun := fun z => gnomonicEmbed m (Um.symm (gnomonicProj m z)) + z (Fin.last m) • northPoleVec m
          map_add' := fun a b => by simp [add_smul]; abel
          map_smul' := fun c a => by simp [smul_add, smul_smul]
          left_inv := fun z => by
            dsimp only
            have h1 : gnomonicProj m (gnomonicEmbed m (Um (gnomonicProj m z)) + z (Fin.last m) • northPoleVec m) =
                Um (gnomonicProj m z) := by
              rw [map_add, map_smul, gnomonicProj_gnomonicEmbed, hproj_np, smul_zero, add_zero]
            have h2 : (gnomonicEmbed m (Um (gnomonicProj m z)) + z (Fin.last m) • northPoleVec m) (Fin.last m) =
                z (Fin.last m) := by simp [northPoleVec]
            rw [h1, Um.symm_apply_apply, h2]
            ext i; refine Fin.lastCases ?_ (fun j => ?_) i
            · simp [northPoleVec]
            · simp [gnomonicProj, Fin.init, northPoleVec, Fin.castSucc_ne_last]
          right_inv := fun z => by
            dsimp only
            have h1 : gnomonicProj m (gnomonicEmbed m (Um.symm (gnomonicProj m z)) + z (Fin.last m) • northPoleVec m) =
                Um.symm (gnomonicProj m z) := by
              rw [map_add, map_smul, gnomonicProj_gnomonicEmbed, hproj_np, smul_zero, add_zero]
            have h2 : (gnomonicEmbed m (Um.symm (gnomonicProj m z)) + z (Fin.last m) • northPoleVec m) (Fin.last m) =
                z (Fin.last m) := by simp [northPoleVec]
            rw [h1, Um.apply_symm_apply, h2]
            ext i; refine Fin.lastCases ?_ (fun j => ?_) i
            · simp [northPoleVec]
            · simp [gnomonicProj, Fin.init, northPoleVec, Fin.castSucc_ne_last] }
      norm_map' := fun z => by
        change ‖gnomonicEmbed m (Um (gnomonicProj m z)) + z (Fin.last m) • northPoleVec m‖ = ‖z‖
        have hsq : ‖gnomonicEmbed m (Um (gnomonicProj m z)) + z (Fin.last m) • northPoleVec m‖ ^ 2 = ‖z‖ ^ 2 := by
          rw [norm_add_sq_real, real_inner_smul_right, inner_gnomonicEmbed_northPoleVec, mul_zero,
            (gnomonicEmbed m).norm_map, Um.norm_map, norm_smul, norm_northPoleVec, mul_one,
            Real.norm_eq_abs, sq_abs, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
            Fin.sum_univ_castSucc, Real.norm_eq_abs, sq_abs]
          have hs : ∑ i : Fin m, ‖(gnomonicProj m z) i‖ ^ 2 = ∑ i : Fin m, ‖z i.castSucc‖ ^ 2 := rfl
          rw [hs]; ring
        nlinarith [norm_nonneg (gnomonicEmbed m (Um (gnomonicProj m z)) + z (Fin.last m) • northPoleVec m),
          norm_nonneg z] }
  let Q : E (m + 1) ≃ₗᵢ[ℝ] E (m + 1) := R.trans Q₀
  refine ⟨Q, r, ?_, hr_pos, ?_⟩
  · change Q₀ (R (northPoleVec m)) = x.1
    have hRnp : R (northPoleVec m) = northPoleVec m := by
      change gnomonicEmbed m (Um (gnomonicProj m (northPoleVec m))) +
        (northPoleVec m) (Fin.last m) • northPoleVec m = northPoleVec m
      rw [hproj_np, map_zero, map_zero, zero_add]
      simp [northPoleVec]
    rw [hRnp, hQ₀]
  · intro i
    have hu_eq : gnomonicSupportFn L Q = fun y => u₀ (Um y) := funext fun y => by
      dsimp only [gnomonicSupportFn, u₀, Q]
      have hRl : R (gnomonicLift y) = gnomonicLift (Um y) := by
        change gnomonicEmbed m (Um (gnomonicProj m (gnomonicLift y))) +
          (gnomonicLift y) (Fin.last m) • northPoleVec m = gnomonicLift (Um y)
        have hp : gnomonicProj m (gnomonicLift y) = y := by
          rw [gnomonicLift, map_add, gnomonicProj_gnomonicEmbed, hproj_np, add_zero]
        rw [hp, gnomonicLift_apply_last, one_smul]; rfl
      change supportFn L (Q₀ (R (gnomonicLift y))) = _; rw [hRl]
    have hgrad_u : ∇ (gnomonicSupportFn L Q) = fun y => Um.symm (∇ u₀ (Um y)) := by
      funext y
      have hdiff := (hu₀_cd2.differentiable (by norm_num)) (Um y)
      have hfd : HasFDerivAt (gnomonicSupportFn L Q)
          ((fderiv ℝ u₀ (Um y)).comp Um.toContinuousLinearMap) y := by
        rw [hu_eq]; exact hdiff.hasFDerivAt.comp y Um.toContinuousLinearMap.hasFDerivAt
      have hgr : HasGradientAt (gnomonicSupportFn L Q) (Um.symm (∇ u₀ (Um y))) y := by
        rw [hasGradientAt_iff_hasFDerivAt]
        convert hfd using 1; ext v
        simp only [toDual_apply_apply, ContinuousLinearMap.comp_apply]
        rw [← Um.inner_map_map, Um.apply_symm_apply, hdiff.hasGradientAt.hasFDerivAt.fderiv]; rfl
      exact hgr.gradient
    have hfd_u : fderiv ℝ (∇ (gnomonicSupportFn L Q)) 0 =
        Um.symm.toContinuousLinearMap.comp (A.comp Um.toContinuousLinearMap) := by
      rw [hgrad_u]
      have hgd : DifferentiableAt ℝ (∇ u₀) (Um 0) := by
        rw [map_zero]
        exact ((toDual ℝ (E m)).symm.contDiff.contDiffAt.comp 0
          (hu₀_cd2.contDiffAt.fderiv_right le_rfl)).differentiableAt one_ne_zero
      have h1 := (Um.symm.toContinuousLinearMap.hasFDerivAt.comp (0 : E m)
        (hgd.hasFDerivAt.comp (0 : E m) Um.toContinuousLinearMap.hasFDerivAt)).fderiv
      change fderiv ℝ (fun y => Um.symm (∇ u₀ (Um y))) 0 = _ at h1
      simpa [A] using h1
    rw [hfd_u]
    simp only [ContinuousLinearMap.comp_apply]
    change Um.symm (A (Um (EuclideanSpace.single i 1))) = _
    rw [hUm_apply i, hA_eb i, map_smul]
    congr 1
    rw [← hUm_apply i, Um.symm_apply_apply]

set_option maxHeartbeats 800000 in
/-- **Equations (I) and (II)**: 1st and 2nd directional derivatives of
`log det D² u(y) = -((m + 2 - α⁻¹)/2) log(1 + ‖y‖²) - α⁻¹ log u(y)` at `y = 0` in a diagonalized
chart `D² u(0) = diag(r)`. Also records total symmetry of the 3rd and 4th partial derivatives. -/
theorem log_det_hessian_derivs_at_zero {m : ℕ} {α : ℝ} (_hα : 0 < α)
    {u : E m → ℝ} (hu_cd : ContDiff ℝ ∞ u) (hu_pos : ∀ y : E m, 0 < u y)
    {r : Fin m → ℝ} (hr : ∀ i, 0 < r i)
    (hdiag : ∀ i : Fin m, fderiv ℝ (∇ u) 0 (EuclideanSpace.single i 1) = r i • EuclideanSpace.single i 1)
    (hdet : ∀ y : E m, (fderiv ℝ (∇ u) y).det =
      (1 + ‖y‖ ^ 2) ^ (-(((m : ℝ) + 2 - α⁻¹) / 2)) * (u y) ^ (-α⁻¹)) :
    let e : Fin m → E m := fun i => EuclideanSpace.single i 1
    let u1 : Fin m → ℝ := fun i => fderiv ℝ u 0 (e i)
    let u3 : Fin m → Fin m → Fin m → ℝ := fun i j k =>
      fderiv ℝ (fun y => fderiv ℝ (fderiv ℝ u) y (e i) (e j)) 0 (e k)
    let u4 : Fin m → Fin m → Fin m → Fin m → ℝ := fun i j k l =>
      fderiv ℝ (fun y => fderiv ℝ (fun z => fderiv ℝ (fderiv ℝ u) z (e i) (e j)) y (e k)) 0 (e l)
    -- Symmetry of `u3` and `u4`
    (∀ i j k, u3 i j k = u3 j i k ∧ u3 i j k = u3 i k j) ∧
    (∀ i j k l, u4 i j k l = u4 k l i j ∧ u4 i j k l = u4 i j l k) ∧
    -- Equation (I)
    (∀ k : Fin m, ∑ i : Fin m, (r i)⁻¹ * u3 i i k = -α⁻¹ * (u1 k / u 0)) ∧
    -- Equation (II)
    (∀ k l : Fin m, ∑ i : Fin m, (r i)⁻¹ * u4 i i k l =
      ∑ i : Fin m, ∑ j : Fin m, (r i)⁻¹ * (r j)⁻¹ * u3 i j k * u3 i j l -
      (if k = l then (m : ℝ) + 2 - α⁻¹ + α⁻¹ * (r k / u 0) else 0) +
      α⁻¹ * (u1 k * u1 l / (u 0) ^ 2)) := by
  intro e u1 u3 u4
  -- Basic smoothness & Hessian matrix `H(y) i j = fderiv (fderiv u) y (e i) (e j)`.
  have hu2 : ContDiff ℝ 2 u := hu_cd.of_le (by simp)
  have hu3 : ContDiff ℝ 3 u := hu_cd.of_le (by simp)
  have hu4 : ContDiff ℝ 4 u := hu_cd.of_le (by simp)
  let H : E m → Matrix (Fin m) (Fin m) ℝ := fun y =>
    Matrix.of fun i j => fderiv ℝ (fderiv ℝ u) y (e i) (e j)
  have hH_cd : ∀ i j, ContDiff ℝ ∞ (fun y => H y i j) := fun i j =>
    (ContinuousLinearMap.apply ℝ ℝ (e j)).contDiff.comp <|
      (ContinuousLinearMap.apply ℝ (E m →L[ℝ] ℝ) (e i)).contDiff.comp <|
        (hu_cd.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)
  have hH_symm : ∀ y i j, H y i j = H y j i := fun y i j =>
    (hu2.contDiffAt).isSymmSndFDerivAt (by norm_num) (e i) (e j)
  have hH0 : ∀ i j, H 0 i j = if i = j then r i else 0 := fun i j => by
    change fderiv ℝ (fderiv ℝ u) 0 (e i) (e j) = _
    rw [← TauCeti.inner_hessianOperator_left, ← TauCeti.fderiv_gradient]
    dsimp only [e]; rw [hdiag i, real_inner_smul_left]
    simp only [EuclideanSpace.inner_single_left, starRingEnd_apply, star_one, one_mul]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  -- Total symmetry of `u3` and `u4` via `isSymmSndFDerivAt`.
  have hu3_symm_ij : ∀ i j k, u3 i j k = u3 j i k := fun i j k => by
    dsimp only [u3]
    rw [show (fun y => fderiv ℝ (fderiv ℝ u) y (e i) (e j)) =
      fun y => fderiv ℝ (fderiv ℝ u) y (e j) (e i) from funext fun y => hH_symm y i j]
  have hu3_symm_jk : ∀ i j k, u3 i j k = u3 i k j := fun i j k => by
    dsimp only [u3]
    have hcd2 : ContDiffAt ℝ 2 (fun y => fderiv ℝ u y (e i)) 0 :=
      ((ContinuousLinearMap.apply ℝ ℝ (e i)).contDiff.comp (hu3.fderiv_right (m := 2) (by norm_num))).contDiffAt
    have hfd_eq : ∀ a, (fun y => fderiv ℝ (fderiv ℝ u) y (e i) (e a)) =
        fun y => fderiv ℝ (fun z => fderiv ℝ u z (e i)) y (e a) := fun a => funext fun y => by
      have h1 := ((ContinuousLinearMap.apply ℝ ℝ (e i)).hasFDerivAt.comp y
        ((hu2.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero y).hasFDerivAt).fderiv
      have h2 : fderiv ℝ (fderiv ℝ u) y (e a) (e i) =
          fderiv ℝ (fun z => fderiv ℝ u z (e i)) y (e a) := (DFunLike.congr_fun h1 (e a)).symm
      rw [show fderiv ℝ (fderiv ℝ u) y (e i) (e a) = fderiv ℝ (fderiv ℝ u) y (e a) (e i) from hH_symm y i a]
      exact h2
    have hfd_apply : ∀ a b, fderiv ℝ (fun y => fderiv ℝ (fun z => fderiv ℝ u z (e i)) y (e a)) 0 (e b) =
        fderiv ℝ (fderiv ℝ (fun z => fderiv ℝ u z (e i))) 0 (e b) (e a) := fun a b => by
      have h1 := ((ContinuousLinearMap.apply ℝ ℝ (e a)).hasFDerivAt.comp 0
        ((hcd2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt).fderiv
      exact DFunLike.congr_fun h1 (e b)
    rw [hfd_eq j, hfd_eq k, hfd_apply j k, hfd_apply k j]
    exact hcd2.isSymmSndFDerivAt (by norm_num) (e k) (e j)
  have hu4_symm_kl : ∀ i j k l, u4 i j k l = u4 i j l k := fun i j k l => by
    dsimp only [u4]
    have hcd2 : ContDiffAt ℝ 2 (fun y => H y i j) 0 := ((hH_cd i j).of_le (by simp)).contDiffAt
    have hfd_apply : ∀ a b, fderiv ℝ (fun y => fderiv ℝ (fun z => H z i j) y (e a)) 0 (e b) =
        fderiv ℝ (fderiv ℝ (fun z => H z i j)) 0 (e b) (e a) := fun a b => by
      have h1 := ((ContinuousLinearMap.apply ℝ ℝ (e a)).hasFDerivAt.comp 0
        ((hcd2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt).fderiv
      exact DFunLike.congr_fun h1 (e b)
    change fderiv ℝ (fun y => fderiv ℝ (fun z => H z i j) y (e k)) 0 (e l) =
      fderiv ℝ (fun y => fderiv ℝ (fun z => H z i j) y (e l)) 0 (e k)
    rw [hfd_apply k l, hfd_apply l k]
    exact hcd2.isSymmSndFDerivAt (by norm_num) (e l) (e k)
  have hu4_symm_jk : ∀ i j k l, u4 i j k l = u4 i k j l := fun i j k l => by
    dsimp only [u4]
    have hfun : (fun y => fderiv ℝ (fun z => fderiv ℝ (fderiv ℝ u) z (e i) (e j)) y (e k)) =
        fun y => fderiv ℝ (fun z => fderiv ℝ (fderiv ℝ u) z (e i) (e k)) y (e j) := funext fun y => by
      have hcd2 : ContDiffAt ℝ 2 (fun z => fderiv ℝ u z (e i)) y :=
        ((ContinuousLinearMap.apply ℝ ℝ (e i)).contDiff.comp (hu3.fderiv_right (m := 2) (by norm_num))).contDiffAt
      have hfd_eq : ∀ a, (fun z => fderiv ℝ (fderiv ℝ u) z (e i) (e a)) =
          fun z => fderiv ℝ (fun w => fderiv ℝ u w (e i)) z (e a) := fun a => funext fun z => by
        have h1 := ((ContinuousLinearMap.apply ℝ ℝ (e i)).hasFDerivAt.comp z
          ((hu2.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero z).hasFDerivAt).fderiv
        have h2 : fderiv ℝ (fderiv ℝ u) z (e a) (e i) =
            fderiv ℝ (fun w => fderiv ℝ u w (e i)) z (e a) := (DFunLike.congr_fun h1 (e a)).symm
        rw [show fderiv ℝ (fderiv ℝ u) z (e i) (e a) = fderiv ℝ (fderiv ℝ u) z (e a) (e i) from hH_symm z i a]
        exact h2
      have hfd_apply : ∀ a b, fderiv ℝ (fun z => fderiv ℝ (fun w => fderiv ℝ u w (e i)) z (e a)) y (e b) =
          fderiv ℝ (fderiv ℝ (fun w => fderiv ℝ u w (e i))) y (e b) (e a) := fun a b => by
        have h1 := ((ContinuousLinearMap.apply ℝ ℝ (e a)).hasFDerivAt.comp y
          ((hcd2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt).fderiv
        exact DFunLike.congr_fun h1 (e b)
      rw [hfd_eq j, hfd_eq k, hfd_apply j k, hfd_apply k j]
      exact hcd2.isSymmSndFDerivAt (by norm_num) (e k) (e j)
    rw [hfun]
  have hu4_symm_ij : ∀ i j k l, u4 i j k l = u4 j i k l := fun i j k l => by
    dsimp only [u4]
    rw [show (fun z => fderiv ℝ (fderiv ℝ u) z (e i) (e j)) =
      fun z => fderiv ℝ (fderiv ℝ u) z (e j) (e i) from funext fun z => hH_symm z i j]
  have hu4_swap_pairs : ∀ i j k l, u4 i j k l = u4 k l i j := fun i j k l => by
    calc u4 i j k l = u4 i k j l := hu4_symm_jk i j k l
      _ = u4 k i j l := hu4_symm_ij i k j l
      _ = u4 k i l j := hu4_symm_kl k i j l
      _ = u4 k l i j := hu4_symm_jk k i l j
  -- Relate `H y` determinant to `hdet y` and differentiate `log (H y).det` once and twice at `0`!
  have hH_det : ∀ y : E m, (H y).det =
      (1 + ‖y‖ ^ 2) ^ (-(((m : ℝ) + 2 - α⁻¹) / 2)) * (u y) ^ (-α⁻¹) := fun y => by
    rw [← hdet y, TauCeti.fderiv_gradient, (EuclideanSpace.basisFun (Fin m) ℝ).det_hessianOperator u y]
    congr 1; ext i j
    simp only [H, Matrix.of_apply, EuclideanSpace.basisFun_apply]
    exact hH_symm y i j
  have hH_det_pos : ∀ y : E m, 0 < (H y).det := fun y => by
    rw [hH_det y]; exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos (hu_pos y) _)
  -- Smooth inverse matrix `Hi(y) = (H y)⁻¹` on `E m`, and `fderiv (log det H) y (e k) = ∑ i j, Hi y i j * ∂_k H y j i`.
  let Hi : E m → Matrix (Fin m) (Fin m) ℝ := fun y => (H y)⁻¹
  have hH_mat_diff : ∀ y, DifferentiableAt ℝ H y := fun y =>
    differentiableAt_pi.mpr fun i => differentiableAt_pi.mpr fun j =>
      ((hH_cd i j).differentiable (by simp)) y
  have hlogdet_eq : ∀ y : E m, Real.log (H y).det =
      -(((m : ℝ) + 2 - α⁻¹) / 2) * Real.log (1 + ‖y‖ ^ 2) - α⁻¹ * Real.log (u y) := fun y => by
    rw [hH_det y, Real.log_mul (Real.rpow_pos_of_pos (by positivity) _).ne'
        (Real.rpow_pos_of_pos (hu_pos y) _).ne',
      Real.log_rpow (by positivity), Real.log_rpow (hu_pos y)]
    ring
  have hfd_logdet_L : ∀ y k, fderiv ℝ (fun z => Real.log (H z).det) y (e k) =
      ∑ i : Fin m, ∑ j : Fin m, Hi y i j * fderiv ℝ (fun z => H z j i) y (e k) := fun y k => by
    have hdet_d : HasFDerivAt (fun z => (H z).det)
        ((fderiv ℝ Matrix.det (H y)).comp (fderiv ℝ H y)) y :=
      (Matrix.differentiable_det (H y)).hasFDerivAt.comp y (hH_mat_diff y).hasFDerivAt
    have hlog_d := (Real.hasDerivAt_log (hH_det_pos y).ne').comp_hasFDerivAt y hdet_d
    change HasFDerivAt (fun z => Real.log (H z).det)
      (((H y).det)⁻¹ • ((fderiv ℝ Matrix.det (H y)).comp (fderiv ℝ H y))) y at hlog_d
    rw [hlog_d.fderiv]
    change ((H y).det)⁻¹ * fderiv ℝ Matrix.det (H y) (fderiv ℝ H y (e k)) = _
    rw [Matrix.fderiv_det_apply_adjugate (𝕜 := ℝ) (H y)]
    have hadj : ((H y).det)⁻¹ • (H y).adjugate = Hi y := by
      dsimp only [Hi]; rw [Matrix.inv_def, Ring.inverse_eq_inv']
    have hentry : ∀ a b, (fderiv ℝ H y (e k)) a b = fderiv ℝ (fun z => H z a b) y (e k) := fun a b => by
      let ev : Matrix (Fin m) (Fin m) ℝ →L[ℝ] ℝ :=
        ({ toFun := fun M => M a b, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
          Matrix (Fin m) (Fin m) ℝ →ₗ[ℝ] ℝ).toContinuousLinearMap
      have h1 := (ev.hasFDerivAt.comp y (hH_mat_diff y).hasFDerivAt).fderiv
      have h2 := DFunLike.congr_fun h1 (e k)
      exact h2.symm
    rw [Matrix.trace, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hentry j i, ← mul_assoc]
    have hHi_ij : Hi y i j = ((H y).det)⁻¹ * (H y).adjugate i j := by
      rw [← hadj]; rfl
    rw [hHi_ij]
  have hfd_logdet_R : ∀ y k, fderiv ℝ (fun z => Real.log (H z).det) y (e k) =
      -((m : ℝ) + 2 - α⁻¹) * (y k / (1 + ‖y‖ ^ 2)) - α⁻¹ * (fderiv ℝ u y (e k) / u y) := fun y k => by
    rw [show (fun z => Real.log (H z).det) =
      fun z => -(((m : ℝ) + 2 - α⁻¹) / 2) * Real.log (1 + ‖z‖ ^ 2) - α⁻¹ * Real.log (u z) from
      funext hlogdet_eq]
    have h1 : HasFDerivAt (fun z : E m => 1 + ‖z‖ ^ 2) ((2 : ℝ) • innerSL ℝ y) y := by
      have hn : HasFDerivAt (fun z : E m => ‖z‖ ^ 2) ((2 : ℝ) • innerSL ℝ y) y :=
        (hasFDerivAt_id y).norm_sq.congr_fderiv (ContinuousLinearMap.ext fun v => by simp)
      exact ((hasFDerivAt_const (1 : ℝ) y).add hn).congr_fderiv (zero_add _)
    have hlog1 := (Real.hasDerivAt_log (by positivity : (1 + ‖y‖ ^ 2) ≠ 0)).comp_hasFDerivAt y h1
    have hlogu := (Real.hasDerivAt_log (hu_pos y).ne').comp_hasFDerivAt y ((hu2.differentiable (by norm_num)) y).hasFDerivAt
    have htot := (hlog1.const_mul (-(((m : ℝ) + 2 - α⁻¹) / 2))).sub (hlogu.const_mul α⁻¹)
    change HasFDerivAt (fun z => -(((m : ℝ) + 2 - α⁻¹) / 2) * Real.log (1 + ‖z‖ ^ 2) - α⁻¹ * Real.log (u z)) _ y at htot
    rw [htot.fderiv]
    change -(((m : ℝ) + 2 - α⁻¹) / 2) * ((1 + ‖y‖ ^ 2)⁻¹ * (2 * ⟪y, e k⟫)) -
      α⁻¹ * ((u y)⁻¹ * fderiv ℝ u y (e k)) = _
    rw [show ⟪y, e k⟫ = y k by dsimp only [e]; rw [EuclideanSpace.inner_single_right]; simp]
    ring
  -- `Hi 0` is diagonal with entries `(r i)⁻¹`.
  have hHi0 : ∀ i j, Hi 0 i j = if i = j then (r i)⁻¹ else 0 := by
    have hH0_diag : H 0 = Matrix.diagonal r := by
      ext i j; rw [hH0 i j, Matrix.diagonal_apply]
    have hHi0_diag : Hi 0 = Matrix.diagonal (fun i => (r i)⁻¹) := by
      dsimp only [Hi]; rw [hH0_diag]
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.diagonal_mul_diagonal]
      have h1 : (fun i => r i * (r i)⁻¹) = fun _ => (1 : ℝ) := funext fun i => mul_inv_cancel₀ (hr i).ne'
      rw [h1, Matrix.diagonal_one]
    intro i j; rw [hHi0_diag, Matrix.diagonal_apply]
  -- **Equation (I)**: evaluate `hfd_logdet_L 0 k = hfd_logdet_R 0 k`.
  have hEq1 : ∀ k : Fin m, ∑ i : Fin m, (r i)⁻¹ * u3 i i k = -α⁻¹ * (u1 k / u 0) := fun k => by
    have h := (hfd_logdet_L 0 k).symm.trans (hfd_logdet_R 0 k)
    simp only [hHi0, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      PiLp.zero_apply, zero_div, mul_zero, zero_sub] at h
    change ∑ i : Fin m, (r i)⁻¹ * fderiv ℝ (fun z => H z i i) 0 (e k) =
      -α⁻¹ * (fderiv ℝ u 0 (e k) / u 0)
    rw [h]; ring
  -- **Equation (II)**: differentiate `hfd_logdet_L y k = hfd_logdet_R y k` at `y = 0` in direction `e l`!
  have hHi_diff : ∀ i j, DifferentiableAt ℝ (fun y => Hi y i j) 0 := fun i j => by
    have hdet_d : DifferentiableAt ℝ (fun y => (H y).det) 0 :=
      (Matrix.differentiable_det (H 0)).comp 0 (hH_mat_diff 0)
    have hadj_d : DifferentiableAt ℝ (fun y => (H y).adjugate i j) 0 := by
      have hfun : (fun y => (H y).adjugate i j) =
          fun y => ((H y).updateRow j (Pi.single i (1 : ℝ))).det := funext fun y => Matrix.adjugate_apply _ i j
      rw [hfun]
      refine (Matrix.differentiable_det _).comp 0 (differentiableAt_pi.mpr fun a => differentiableAt_pi.mpr fun b => ?_)
      by_cases ha : a = j
      · subst ha; simp [Matrix.updateRow_self]
      · simp only [Matrix.updateRow_ne ha]; exact ((hH_cd a b).differentiable (by simp)) 0
    have hfun : (fun y => Hi y i j) = fun y => ((H y).det)⁻¹ * (H y).adjugate i j := funext fun y => by
      dsimp only [Hi]; rw [Matrix.inv_def, Ring.inverse_eq_inv']; rfl
    rw [hfun]
    exact (hdet_d.inv (hH_det_pos 0).ne').mul hadj_d
  have hfd_Hi0 : ∀ i j l, fderiv ℝ (fun y => Hi y i j) 0 (e l) = -(r i)⁻¹ * (r j)⁻¹ * u3 i j l := fun i j l => by
    -- Differentiate `∑ a, Hi y i a * H y a j = δ_{ij}` at `y = 0`!
    have hprod_const : ∀ y : E m, ∑ a : Fin m, Hi y i a * H y a j = if i = j then 1 else 0 := fun y => by
      have h1 := congrFun (congrFun (Matrix.nonsing_inv_mul (H y) (isUnit_iff_ne_zero.mpr (hH_det_pos y).ne')) i) j
      simpa [Hi, Matrix.mul_apply, Matrix.one_apply] using h1
    have hsum_d : HasFDerivAt (fun y => ∑ a : Fin m, Hi y i a * H y a j)
        (∑ a : Fin m, (H 0 a j • fderiv ℝ (fun y => Hi y i a) 0 +
          Hi 0 i a • fderiv ℝ (fun y => H y a j) 0)) 0 := by
      have h := HasFDerivAt.sum fun a (_ : a ∈ Finset.univ) =>
        ((hHi_diff i a).hasFDerivAt.mul (((hH_cd a j).differentiable (by simp)) 0).hasFDerivAt)
      have hfun : (∑ a : Fin m, (fun y => Hi y i a) * fun y => H y a j) =
          fun y => ∑ a : Fin m, Hi y i a * H y a j :=
        funext fun y => by simp [Finset.sum_apply]
      rw [hfun] at h
      refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
      simp only [FunLike.coe_sum, Finset.sum_apply, clm_add_apply, clm_smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun a _ => by ring
    have h0_d : HasFDerivAt (fun y : E m => ∑ a : Fin m, Hi y i a * H y a j) (0 : E m →L[ℝ] ℝ) 0 := by
      rw [show (fun y => ∑ a : Fin m, Hi y i a * H y a j) = fun _ => (if i = j then 1 else 0) from
        funext hprod_const]
      exact hasFDerivAt_const _ 0
    have heq0 := DFunLike.congr_fun (hsum_d.unique h0_d) (e l)
    simp only [FunLike.coe_sum, Finset.sum_apply, clm_add_apply,
      clm_smul_apply, smul_eq_mul, hH0, hHi0, clm_zero_apply] at heq0
    rw [Finset.sum_add_distrib] at heq0
    have hs1 : ∑ a : Fin m, (if a = j then r a else 0) * fderiv ℝ (fun y => Hi y i a) 0 (e l) =
        r j * fderiv ℝ (fun y => Hi y i j) 0 (e l) := by
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hs2 : ∑ a : Fin m, (if i = a then (r i)⁻¹ else 0) * fderiv ℝ (fun y => H y a j) 0 (e l) =
        (r i)⁻¹ * u3 i j l := by
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; rfl
    rw [hs1, hs2] at heq0
    have hmul : r j * fderiv ℝ (fun y => Hi y i j) 0 (e l) = -((r i)⁻¹ * u3 i j l) := by linarith
    have := congrArg (fun t => (r j)⁻¹ * t) hmul
    rw [← mul_assoc, inv_mul_cancel₀ (hr j).ne', one_mul] at this
    rw [this]; ring
  have hEq2 : ∀ k l : Fin m, ∑ i : Fin m, (r i)⁻¹ * u4 i i k l =
      ∑ i : Fin m, ∑ j : Fin m, (r i)⁻¹ * (r j)⁻¹ * u3 i j k * u3 i j l -
      (if k = l then (m : ℝ) + 2 - α⁻¹ + α⁻¹ * (r k / u 0) else 0) +
      α⁻¹ * (u1 k * u1 l / (u 0) ^ 2) := fun k l => by
    let proj_k : E m →L[ℝ] ℝ := EuclideanSpace.proj k
    have hL_d : HasFDerivAt (fun y => fderiv ℝ (fun z => Real.log (H z).det) y (e k))
        (∑ i : Fin m, ∑ j : Fin m,
          (fderiv ℝ (fun z => H z j i) 0 (e k) • fderiv ℝ (fun y => Hi y i j) 0 +
            Hi 0 i j • fderiv ℝ (fun y => fderiv ℝ (fun z => H z j i) y (e k)) 0)) 0 := by
      rw [show (fun y => fderiv ℝ (fun z => Real.log (H z).det) y (e k)) =
        fun y => ∑ i : Fin m, ∑ j : Fin m, Hi y i j * fderiv ℝ (fun z => H z j i) y (e k) from
        funext fun y => hfd_logdet_L y k]
      have hH_fd_diff : ∀ i j, DifferentiableAt ℝ (fun y => fderiv ℝ (fun z => H z j i) y (e k)) 0 := fun i j =>
        ((ContinuousLinearMap.apply ℝ ℝ (e k)).contDiff.comp
          ((hH_cd j i).fderiv_right (m := ∞) (by simp))).differentiable (by simp) 0
      have h := HasFDerivAt.sum fun i (_ : i ∈ Finset.univ) =>
        HasFDerivAt.sum fun j (_ : j ∈ Finset.univ) =>
          (hHi_diff i j).hasFDerivAt.mul (hH_fd_diff i j).hasFDerivAt
      have hfun : (∑ i : Fin m, ∑ j : Fin m,
            (fun y => Hi y i j) * fun y => fderiv ℝ (fun z => H z j i) y (e k)) =
          fun y => ∑ i : Fin m, ∑ j : Fin m, Hi y i j * fderiv ℝ (fun z => H z j i) y (e k) :=
        funext fun y => by simp [Finset.sum_apply]
      rw [hfun] at h
      refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
      simp only [FunLike.coe_sum, Finset.sum_apply, clm_add_apply, clm_smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hR_d : HasFDerivAt (fun y => fderiv ℝ (fun z => Real.log (H z).det) y (e k))
        ((-((m : ℝ) + 2 - α⁻¹)) • proj_k -
          α⁻¹ • ((u 0)⁻¹ • fderiv ℝ (fun y => fderiv ℝ u y (e k)) 0 -
            (u1 k / (u 0) ^ 2) • fderiv ℝ u 0)) 0 := by
      rw [show (fun y => fderiv ℝ (fun z => Real.log (H z).det) y (e k)) =
        fun y => -((m : ℝ) + 2 - α⁻¹) * (y k / (1 + ‖y‖ ^ 2)) - α⁻¹ * (fderiv ℝ u y (e k) / u y) from
        funext fun y => hfd_logdet_R y k]
      have h1 : HasFDerivAt (fun y : E m => y k / (1 + ‖y‖ ^ 2)) proj_k 0 := by
        let g : E m → ℝ := fun y => 1 + ‖y‖ ^ 2
        have hg_eq : (fun y : E m => y k / (1 + ‖y‖ ^ 2)) = fun y => proj_k y * (g y)⁻¹ :=
          funext fun y => div_eq_mul_inv _ _
        rw [hg_eq]
        have hn : HasFDerivAt g (0 : E m →L[ℝ] ℝ) 0 := by
          have hsq : HasFDerivAt (fun y : E m => ‖y‖ ^ 2) (0 : E m →L[ℝ] ℝ) 0 :=
            (hasFDerivAt_id (0 : E m)).norm_sq.congr_fderiv (ContinuousLinearMap.ext fun v => by simp)
          exact ((hasFDerivAt_const (1 : ℝ) 0).add hsq).congr_fderiv (add_zero _)
        have hg0 : g 0 ≠ 0 := by simp [g]
        have hn_inv := (hasDerivAt_inv hg0).comp_hasFDerivAt 0 hn
        have hq := proj_k.hasFDerivAt.mul hn_inv
        refine hq.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
        simp only [clm_add_apply, clm_smul_apply, smul_eq_mul, Function.comp_apply, clm_zero_apply, g, norm_zero]
        ring
      have h2 : HasFDerivAt (fun y : E m => fderiv ℝ u y (e k) / u y)
          ((u 0)⁻¹ • fderiv ℝ (fun y => fderiv ℝ u y (e k)) 0 - (u1 k / (u 0) ^ 2) • fderiv ℝ u 0) 0 := by
        rw [show (fun y : E m => fderiv ℝ u y (e k) / u y) =
          fun y => fderiv ℝ u y (e k) * (u y)⁻¹ from funext fun y => div_eq_mul_inv _ _]
        have hnum_diff : DifferentiableAt ℝ (fun y => fderiv ℝ u y (e k)) 0 :=
          ((ContinuousLinearMap.apply ℝ ℝ (e k)).contDiff.comp
            (hu2.fderiv_right (m := 1) (by norm_num))).differentiable one_ne_zero 0
        have hden_inv := (hasDerivAt_inv (hu_pos 0).ne').comp_hasFDerivAt 0
          ((hu2.differentiable (by norm_num) 0).hasFDerivAt)
        have hq := hnum_diff.hasFDerivAt.mul hden_inv
        refine hq.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
        simp only [clm_add_apply, clm_sub_apply, clm_smul_apply, smul_eq_mul, Function.comp_apply, u1]
        field_simp [(hu_pos 0).ne']; ring
      exact (h1.const_mul (-((m : ℝ) + 2 - α⁻¹))).sub (h2.const_mul α⁻¹)
    have heq := DFunLike.congr_fun (hL_d.unique hR_d) (e l)
    simp only [FunLike.coe_sum, Finset.sum_apply, clm_add_apply, clm_sub_apply, clm_smul_apply,
      smul_eq_mul, hHi0] at heq
    have hproj_kl : proj_k (e l) = if k = l then 1 else 0 := by
      change (EuclideanSpace.single l (1 : ℝ)) k = _
      by_cases hkl : k = l
      · subst hkl; simp
      · simp [hkl]
    have hL_simp : ∑ i : Fin m, ∑ j : Fin m,
        (fderiv ℝ (fun z => H z j i) 0 (e k) * fderiv ℝ (fun y => Hi y i j) 0 (e l) +
          (if i = j then (r i)⁻¹ else 0) * fderiv ℝ (fun y => fderiv ℝ (fun z => H z j i) y (e k)) 0 (e l)) =
        -(∑ i : Fin m, ∑ j : Fin m, (r i)⁻¹ * (r j)⁻¹ * u3 i j k * u3 i j l) +
          ∑ i : Fin m, (r i)⁻¹ * u4 i i k l := by
      simp_rw [Finset.sum_add_distrib]
      congr 1
      · rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hfd_Hi0 i j l]
        change u3 j i k * (-(r i)⁻¹ * (r j)⁻¹ * u3 i j l) = _
        rw [hu3_symm_ij j i k]; ring
      · refine Finset.sum_congr rfl fun i _ => ?_
        simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; rfl
    have hfd_uk : fderiv ℝ (fun y => fderiv ℝ u y (e k)) 0 (e l) = if k = l then r k else 0 := by
      have h1 := ((ContinuousLinearMap.apply ℝ ℝ (e k)).hasFDerivAt.comp 0
        ((hu2.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero 0).hasFDerivAt).fderiv
      have h2 : fderiv ℝ (fun y => fderiv ℝ u y (e k)) 0 (e l) = fderiv ℝ (fderiv ℝ u) 0 (e l) (e k) :=
        DFunLike.congr_fun h1 (e l)
      rw [h2]; change H 0 l k = _
      rw [hH_symm 0 l k, hH0 k l]
    rw [hL_simp, hfd_uk, hproj_kl] at heq
    change -(∑ i : Fin m, ∑ j : Fin m, (r i)⁻¹ * (r j)⁻¹ * u3 i j k * u3 i j l) +
        ∑ i : Fin m, (r i)⁻¹ * u4 i i k l =
      -((m : ℝ) + 2 - α⁻¹) * (if k = l then 1 else 0) -
        α⁻¹ * ((u 0)⁻¹ * (if k = l then r k else 0) - u1 k / (u 0) ^ 2 * u1 l) at heq
    by_cases hkl : k = l
    · simp only [hkl, ↓reduceIte] at heq ⊢
      have h1 : (u 0)⁻¹ * r l = r l / u 0 := by rw [div_eq_inv_mul]
      have h2 : u1 l / (u 0) ^ 2 * u1 l = u1 l * u1 l / (u 0) ^ 2 := by ring
      rw [h1, h2, mul_sub] at heq
      linarith
    · simp only [hkl, ↓reduceIte] at heq ⊢
      have h2 : u1 k / (u 0) ^ 2 * u1 l = u1 k * u1 l / (u 0) ^ 2 := by ring
      rw [h2, mul_zero, mul_zero, zero_sub, zero_sub, mul_neg, neg_neg] at heq
      linarith
  exact ⟨fun i j k => ⟨hu3_symm_ij i j k, hu3_symm_jk i j k⟩,
    fun i j k l => ⟨hu4_swap_pairs i j k l, hu4_symm_kl i j k l⟩, hEq1, hEq2⟩

end DiagAndLogDet

end UnifiedFlow.Rigidity.BCD
