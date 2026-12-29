module

public import UnifiedFlow.Lemma7Matrix
import TauCeti.LinearAlgebra.Matrix.OneSubVecMulVec

/-! # The radial parametrization in the Appendix

The extension R of the radial function is homogeneous of degree −1.
Thus Y(x) = R(x)x is constant along each ray. -/

@[expose] public section
noncomputable section

open Set Metric Real ConvexBody Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open RadiiFlow

namespace UnifiedFlow.Polar

variable {n : ℕ} {D : Set ℝ} {t p : ℝ} {φ : Profile n}

namespace Body

variable (A : Body n)
def R (x : Ambient n) := (A.dual.K.innerSupportFun x)⁻¹
def Y (x : Ambient n) := A.R x • x

theorem R_eq (u : Directions n) : A.R u.val = A.r u := (A.r_eq u).symm

theorem Y_eq (u : Directions n) : A.Y u.val = A.X (A.dual.dir u) := by
  rw [A.radial_parametrization,Y,R_eq]

theorem R_smooth (u : Directions n) : ContDiffAt ℝ ∞ A.R u.val :=
  (A.dual.support_smooth u).inv (A.dual.h_pos u).ne'

theorem R_differential {x : Ambient n} (hx : x ≠ 0) :
    fderiv ℝ A.R x = -(A.R x)^2 • fderiv ℝ A.dual.K.innerSupportFun x := by
  let h := A.dual.K.innerSupportFun
  have hh : ContDiffAt ℝ ∞ h x := ((isSmoothStrictlyConvex_def _).mp A.dual.smooth).1.contDiffAt
    (isClosed_singleton.isOpen_compl.mem_nhds hx)
  have he : 0 < h x := (A.dual.K.innerSupportFun_pos_iff A.dual.inside).mpr hx
  have hd := (hasDerivAt_inv he.ne').comp_hasFDerivAt x
    (hh.differentiableAt (by simp)).hasFDerivAt
  simpa only [R,inv_pow] using! hd.fderiv

def radialGrad (u : Directions n) := -(A.r u)^2 • A.dual.grad u

theorem radialGrad_tangent (u : Directions n) : ⟪A.radialGrad u,u.val⟫ = 0 := by
  rw [radialGrad,real_inner_smul_left,grad_tangent,mul_zero]

theorem dr (u : Directions n) (v : Tangent u) :
    fderiv ℝ A.R u.val v.val = ⟪A.radialGrad u,v.val⟫ := by
  have hv := Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.property
  rw [radialGrad,grad,real_inner_smul_left,inner_sub_left,real_inner_smul_left,hv,mul_zero,sub_zero,
    A.R_differential (norm_ne_zero_iff.mp (by simp)),R_eq,X,inner_gradient_left]
  rfl

theorem dY_apply {x : Ambient n} (hx : x ≠ 0) (v : Ambient n) :
    fderiv ℝ A.Y x v = A.R x • v + fderiv ℝ A.R x v • x := by
  have hs : ContDiffAt ℝ ∞ A.R x :=
    (((isSmoothStrictlyConvex_def _).mp A.dual.smooth).1.contDiffAt
      (isClosed_singleton.isOpen_compl.mem_nhds hx)).inv
        ((A.dual.K.innerSupportFun_pos_iff A.dual.inside).mpr hx).ne'
  exact DFunLike.congr_fun
    (((hs.differentiableAt (by simp)).hasFDerivAt.smul (hasFDerivAt_id x)).fderiv) v

def metric (u : Directions n) (v w : Tangent u) :=
  ⟪fderiv ℝ A.Y u.val v.val,fderiv ℝ A.Y u.val w.val⟫

/-- Formula (a) of the Appendix. -/
theorem metric_eq (u : Directions n) (v w : Tangent u) :
    A.metric u v w = (A.r u)^2 * ⟪v,w⟫ +
      ⟪A.radialGrad u,v.val⟫ * ⟪A.radialGrad u,w.val⟫ := by
  have hu : u.val ≠ 0 := norm_ne_zero_iff.mp (by simp)
  have hv := Submodule.mem_orthogonal_singleton_iff_inner_left.mp v.property
  have hw := Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.property
  rw [metric,A.dY_apply hu,A.dY_apply hu,A.R_eq,A.dr,A.dr]
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    hv,hw,real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere]
  change _ = _ * ⟪v.val,w.val⟫ + _
  ring

def length (u : Directions n) := Real.sqrt ((A.r u)^2 + ‖A.radialGrad u‖^2)

theorem normal_numerator (u : Directions n) :
    A.r u • u.val - A.radialGrad u = (A.r u)^2 • A.dual.X u := by
  rw [A.dual.X_eq,radialGrad,neg_smul,sub_neg_eq_add,smul_add,smul_smul,A.h_dual,
    sq,mul_assoc,mul_inv_cancel₀ (A.r_pos u).ne',mul_one]

theorem length_eq (u : Directions n) : A.length u = (A.r u)^2 * ‖A.dual.X u‖ := by
  have he : ‖A.r u • u.val - A.radialGrad u‖^2 = (A.r u)^2 + ‖A.radialGrad u‖^2 := by
    rw [norm_sub_sq_real,real_inner_smul_left,real_inner_comm,A.radialGrad_tangent,norm_smul,
      norm_eq_of_mem_sphere,Real.norm_of_nonneg (A.r_pos u).le]
    ring
  rw [length,← he,Real.sqrt_sq (norm_nonneg _),A.normal_numerator,norm_smul,
    Real.norm_of_nonneg (sq_nonneg _)]

theorem length_pos (u : Directions n) : 0 < A.length u := by
  rw [A.length_eq]
  exact mul_pos (pow_pos (A.r_pos u) _) (norm_pos_iff.mpr (A.dual.X_ne_zero u))

/-- Formula (b). -/
theorem normal_eq (u : Directions n) :
    (A.dual.dir u).val = (A.length u)⁻¹ • (A.r u • u.val - A.radialGrad u) := by
  rw [A.normal_numerator,A.length_eq,smul_smul,mul_inv,mul_comm ((A.r u)^2)⁻¹,
    inv_mul_cancel_right₀ (pow_pos (A.r_pos u) 2).ne',A.dual.dir_eq]

/-- Formula (c). -/
theorem radial_height (u : Directions n) : A.h (A.dual.dir u) = (A.r u)^2 / A.length u := by
  rw [A.h_dir',A.length_eq]
  field_simp [(A.r_pos u).ne']

def metricMatrix {u : Directions n} (e : OrthonormalBasis (Fin n) ℝ (Tangent u)) :=
  Matrix.of fun i j => A.metric u (e i) (e j)

/-- In an orthonormal frame for the round metric, this is the
determinant ratio used in the proof of Lemma 11. -/
theorem metric_det {u : Directions n} (e : OrthonormalBasis (Fin n) ℝ (Tangent u)) :
    (A.metricMatrix e).det = (A.r u)^(2*n-2) * ((A.r u)^2 + ‖A.radialGrad u‖^2) := by
  let v : Tangent u := ⟨A.radialGrad u,Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
    (A.radialGrad_tangent u)⟩
  let V : Fin n → ℝ := fun i => ⟪v,e i⟫
  have he : dotProduct V V = ‖A.radialGrad u‖^2 := by
    change ∑ i, V i * V i = ‖v‖^2
    rw [← real_inner_self_eq_norm_sq,← e.sum_inner_mul_inner]
    exact Finset.sum_congr rfl fun i _ => by unfold V; rw [real_inner_comm (e i) v]
  have hp := A.r_pos u
  have he' : A.metricMatrix e = (A.r u)^2 • (1 + ((A.r u)^2)⁻¹ • Matrix.vecMulVec V V) := by
    ext i j
    rw [metricMatrix,Matrix.of_apply,A.metric_eq,OrthonormalBasis.inner_eq_ite,
      Matrix.smul_apply,Matrix.add_apply,Matrix.one_apply,Matrix.smul_apply,
      Matrix.vecMulVec_apply,smul_eq_mul,smul_eq_mul,mul_add,
      mul_inv_cancel_left₀ (pow_pos hp _).ne']
    rfl
  have hn := A.dim
  have hpow : ((A.r u)^2)^n = (A.r u)^(2*n-2) * (A.r u)^2 := by
    rw [← pow_mul,← pow_add,Nat.sub_add_cancel (by omega)]
  rw [he',Matrix.det_smul,Fintype.card_fin,TauCeti.det_one_add_smul_vecMulVec,he,hpow]
  field_simp

end Body
end UnifiedFlow.Polar
