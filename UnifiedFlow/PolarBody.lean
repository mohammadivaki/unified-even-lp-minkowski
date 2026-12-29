module

public import UnifiedFlow.RigidityBody
public import RadiiFlow.MotionUnique
public import ChristoffelMinkowski.SupportRadiusPrincipal
public import PaperLib.Geometry.Convex.PolarSection

/-! # The polar body in Lemmas 7 and 11 -/

@[expose] public section
noncomputable section

open Set Metric Real ConvexBody Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open RadiiFlow

namespace UnifiedFlow.Polar

variable {n : ℕ}

/-- A smooth strictly convex body with the origin in its interior. -/
structure Body (n : ℕ) where
  K : ConvexBody (Ambient n)
  dim : 0 < n
  inside : (0 : Ambient n) ∈ interior (K : Set (Ambient n))
  smooth : K.IsSmoothStrictlyConvex

namespace Body
variable (A : Body n)

include A in
theorem dimension : 2 ≤ Module.finrank ℝ (Ambient n) := by
  rw [finrank_euclideanSpace_fin]
  exact Nat.succ_le_succ A.dim

def dual : Body n where
  K := A.K.polarBody A.inside
  dim := A.dim
  inside := A.K.zero_mem_interior_polarBody A.inside
  smooth := A.smooth.polarBody A.dimension A.inside

@[simp] theorem dual_dual : A.dual.dual = A := by
  have he : A.dual.dual.K = A.K := A.K.polarBody_polarBody A.inside
  exact (show ∀ B : Body n, B.K = A.K → B = A by
    rintro ⟨B,h₀,h₁,h₂⟩ h
    cases A
    cases h
    rfl) _ he

def h (u : Directions n) := A.K.innerSupportFun u.val
def S (u : Directions n) := (A.K.gaussCurvature u)⁻¹
def X (u : Directions n) := gradient A.K.innerSupportFun u.val
def dir (u : Directions n) := A.K.polarGaussDir A.smooth.isC2Plus A.inside u
def grad (u : Directions n) := A.X u - A.h u • u.val
def r (u : Directions n) := Convex.radialFun (A.K : Set (Ambient n)) u.val

theorem h_pos (u : Directions n) : 0 < A.h u :=
  (A.K.zero_mem_interior_iff_forall_sphere_pos.mp A.inside) u

theorem S_pos (u : Directions n) : 0 < A.S u :=
  inv_pos.mpr (A.smooth.isC2Plus.gaussCurvature_pos u)

theorem X_ne_zero (u : Directions n) : A.X u ≠ 0 :=
  A.smooth.isC2Plus.gradient_innerSupportFun_ne_zero A.inside u

theorem X_normal (u : Directions n) : ⟪A.X u,u.val⟫ = A.h u :=
  inner_gradient_self_eq (isC2Plus_iff.mp A.smooth.isC2Plus).1
    (fun z _ ha => A.K.innerSupportFun_smul_of_nonneg z ha)
    (norm_ne_zero_iff.mp (by simp : ‖u.val‖ ≠ 0))

theorem grad_tangent (u : Directions n) : ⟪A.grad u,u.val⟫ = 0 := by
  simp [grad,inner_sub_left,A.X_normal,real_inner_smul_left]

theorem X_eq (u : Directions n) : A.X u = A.h u • u.val + A.grad u := by
  simp [grad]

theorem X_sq (u : Directions n) : ‖A.X u‖^2 = (A.h u)^2 + ‖A.grad u‖^2 := by
  rw [A.X_eq,norm_add_sq_real,real_inner_smul_left,real_inner_comm (A.grad u) u.val,
    A.grad_tangent,norm_smul,norm_eq_of_mem_sphere,Real.norm_eq_abs,mul_one,sq_abs]
  ring

theorem dir_eq (u : Directions n) : (A.dir u).val = ‖A.X u‖⁻¹ • A.X u :=
  coe_polarGaussDir A.smooth.isC2Plus A.inside u

theorem dir_dual (u : Directions n) : A.dual.dir (A.dir u) = u :=
  polarBody_polarGaussDir_involutive A.smooth A.dimension A.inside u

theorem dir_dual' (u : Directions n) : A.dir (A.dual.dir u) = u := by
  simpa only [dual_dual] using A.dual.dir_dual u

/-- Reciprocal radial function, as in the Appendix. -/
theorem h_dual (u : Directions n) : A.dual.h u = (A.r u)⁻¹ :=
  A.K.innerSupportFun_polarBody_eq_inv_radialFun A.inside
    (norm_ne_zero_iff.mp (by simp : ‖u.val‖ ≠ 0))

theorem r_eq (u : Directions n) : A.r u = (A.dual.h u)⁻¹ := by rw [A.h_dual,inv_inv]

theorem r_pos (u : Directions n) : 0 < A.r u := by
  rw [A.r_eq]
  exact inv_pos.mpr (A.dual.h_pos u)

theorem h_dir (u : Directions n) : A.dual.h (A.dir u) = ‖A.X u‖⁻¹ :=
  polarBody_innerSupportFun_polarGaussDir A.smooth A.inside u

theorem h_dir' (u : Directions n) : A.h (A.dual.dir u) = ‖A.dual.X u‖⁻¹ := by
  simpa only [dual_dual] using A.dual.h_dir u

theorem radial_parametrization (u : Directions n) :
    A.X (A.dual.dir u) = A.r u • u.val := by
  have he : A.dual.dual.X (A.dual.dir u) = (A.dual.h u)⁻¹ • u.val :=
    polarBody_gradient_polarGaussDir A.dual.smooth A.dimension A.dual.inside u
  rwa [dual_dual,← A.r_eq] at he

theorem gradient_value (u : Directions n) :
    A.dual.K.innerSupportFun (A.X u) = 1 :=
  polarBody_innerSupportFun_gradient A.smooth A.inside u

/-- The determinant identity in the Appendix in terms of h and h*. -/
theorem polar_curvature (u : Directions n) :
    A.h (A.dual.dir u) ^ (n+2) * A.dual.h u ^ (n+2) *
      (A.S (A.dual.dir u) * A.dual.S u) = 1 := by
  let _ : Fact (Module.finrank ℝ (Ambient n) = n + 1) := ⟨finrank_euclideanSpace_fin⟩
  have he := polarBody_gaussCurvature_eq_one (n:=n) A.dim A.smooth A.inside (A.dual.dir u)
  change A.h (A.dual.dir u) ^ (n+2) * A.dual.h (A.dir (A.dual.dir u)) ^ (n+2) /
    (A.K.gaussCurvature (A.dual.dir u) * A.dual.K.gaussCurvature (A.dir (A.dual.dir u))) = 1 at he
  rw [A.dir_dual',div_eq_mul_inv,mul_inv] at he
  exact he

theorem density : HasDensity n A.h A.S := by
  intro u
  obtain ⟨_,_,e,ρ,_,_,he,hρ,_⟩ := Paper.principal_radii_curvatures A.smooth.isC2Plus
    ⟨0,A.inside⟩ u
  refine ⟨ρ,hρ,?_⟩
  have he' : LinearMap.toMatrix e.toBasis e.toBasis (tangentialHessian A.K.innerSupportFun u.val)
      = Matrix.diagonal ρ := by
    ext i j
    rw [LinearMap.toMatrix_apply,OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply,OrthonormalBasis.coe_toBasis,he]
    rw [real_inner_smul_right,OrthonormalBasis.inner_eq_ite,Matrix.diagonal_apply]
    split <;> simp_all
  rw [S,gaussCurvature_def,inv_inv,← LinearMap.det_toMatrix e.toBasis,he',Matrix.det_diagonal,
    sigma,pk_top,Nat.choose_self,Nat.cast_one,div_one]

end Body
end UnifiedFlow.Polar
