module

public import RadiiFlow.EntropyMixed
public import UnifiedFlow.Vendor.PaperLib.Geometry.Convex.CentroaffineSupport.PolarDuality

/-! # The Gauss curvature of a soliton

In the last paragraph on p. 272 the equation for the limit has a positive
constant. A dilation reduces the isotropic equation to 𝒦 = h^(1−p). -/

@[expose] public section
noncomputable section

open Set Real ConvexBody
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical ChristoffelMinkowski.Introduction
open RadiiFlow

namespace UnifiedFlow.Rigidity

variable {n : ℕ} {h s : Profile n} {p c : ℝ}

/-- The product of the principal radii is the reciprocal Gauss curvature. -/
theorem gauss_curvature {B : WeakLimit.Support (Ambient n) n} (hB : B.Strict) (u : Directions n) :
    (supportBody B).gaussCurvature u = (Entropy.bodyS n B u)⁻¹ := by
  let e := Newton.basis B u
  have he : LinearMap.toMatrix e.toBasis e.toBasis (B.dGauss u) = Matrix.diagonal (B.radii u) := by
    ext i j
    rw [LinearMap.toMatrix_apply,OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply]
    simp [e,B.dGauss_component,OrthonormalBasis.inner_eq_ite,Matrix.diagonal_apply,mul_ite]
  rw [gaussCurvature_def,supportBody_hessian B hB,← LinearMap.det_toMatrix e.toBasis,
    he,Matrix.det_diagonal,Entropy.bodyS,sigma,pk_top,Nat.choose_self,Nat.cast_one,div_one]

/-- The body corresponding to a smooth positive support with positive radii. -/
theorem body_of_density (hy : ∃ y : Spherical.Space n, ⇑(Spherical.Space.S n y) = h)
    (hh : ∀ u, 0 < h u) (hs : HasDensity n h s) :
    ∃ K : ConvexBody (Ambient n), (0 : Ambient n) ∈ interior (K : Set (Ambient n)) ∧
      K.IsSmoothStrictlyConvex ∧ ∀ u : Directions n,
        K.innerSupportFun u.val = h u ∧ K.gaussCurvature u = (s u)⁻¹ := by
  obtain ⟨B,hB,rfl,rfl⟩ := Entropy.support_of_profile hy hh hs
  refine ⟨supportBody B,supportBody_inside B,?_,
    fun u => ⟨supportBody_sphere B hB u,gauss_curvature hB u⟩⟩
  rw [isSmoothStrictlyConvex_def]
  refine ⟨?_,supportBody_isC2Plus B hB⟩
  rw [supportBody_homogeneous B hB]
  exact fun _ hx => (Spherical.Cone.smooth B hx).contDiffWithinAt

/-- Dilation of a smooth isotropic solution of (1-3). -/
theorem unit_equation (hp : p < 1)
    (hy : ∃ y : Spherical.Space n, ⇑(Spherical.Space.S n y) = h)
    (hh : Soliton n p (fun _ => 1) h c) :
    ∃ a : ℝ, 0 < a ∧ ∃ K : ConvexBody (Ambient n),
      (0 : Ambient n) ∈ interior (K : Set (Ambient n)) ∧ K.IsSmoothStrictlyConvex ∧
      (∀ u : Directions n, K.innerSupportFun u.val = a * h u) ∧
      ∀ u : Directions n, K.gaussCurvature u = K.innerSupportFun u.val ^ (1-p) := by
  obtain ⟨y,rfl⟩ := hy
  obtain ⟨hpos,hc,s,hs,he⟩ := hh
  let d := 1 + (n:ℝ) - p
  have hd : 0 < d := by unfold d; linarith [Nat.cast_nonneg (α:=ℝ) n]
  let a := (c⁻¹) ^ d⁻¹
  have ha : 0 < a := rpow_pos_of_pos (inv_pos.mpr hc) _
  have had : a ^ d = c⁻¹ := by
    rw [show a = (c⁻¹) ^ d⁻¹ from rfl,← rpow_mul (inv_pos.mpr hc).le,
      inv_mul_cancel₀ hd.ne',rpow_one]
  have hy' : ∃ w : Spherical.Space n, ⇑(Spherical.Space.S n w) =
      fun u => a * Spherical.Space.S n y u := by
    refine ⟨a • y,?_⟩
    rw [map_smul]
    rfl
  obtain ⟨K,hK,hsK,hval⟩ := body_of_density hy' (fun u => mul_pos ha (hpos u)) (hs.scale ha)
  refine ⟨a,ha,K,hK,hsK,fun u => (hval u).1,fun u => ?_⟩
  have h := rate_scale ha (hpos u) n p 1 (s u)
  rw [he,had,inv_mul_cancel₀ hc.ne',RadiiFlow.rate,one_mul] at h
  rw [(hval u).1,(hval u).2]
  exact (eq_inv_of_mul_eq_one_left h).symm

end UnifiedFlow.Rigidity
