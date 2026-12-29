module

public import UnifiedFlow.PolarGeometry

/-! # The second fundamental form in the radial parametrization -/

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
private theorem differential {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Ambient n → E} {x : Ambient n} (h : ContDiffAt ℝ ∞ f x) (v w : Ambient n) :
    fderiv ℝ (fun y => fderiv ℝ f y w) x v = fderiv ℝ (fderiv ℝ f) x v w := by
  have hd := ((h.fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have he := DFunLike.congr_fun (hd.clm_apply (hasFDerivAt_const w x)).fderiv v
  simpa using he

theorem dY_second (u : Directions n) (v w : Ambient n) :
    fderiv ℝ (fderiv ℝ A.Y) u.val v w =
      fderiv ℝ A.R u.val v • w + (fderiv ℝ A.R u.val w • v +
        fderiv ℝ (fderiv ℝ A.R) u.val v w • u.val) := by
  have hu : u.val ≠ 0 := norm_ne_zero_iff.mp (by simp)
  have hc := A.R_smooth u
  have hy : ContDiffAt ℝ ∞ A.Y u.val := hc.smul contDiffAt_id
  have hd := (hc.differentiableAt (by simp)).hasFDerivAt
  have hd' := ((hc.fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  let G := fun x => fderiv ℝ A.R x w
  have he : (fun x => fderiv ℝ A.Y x w) =ᶠ[𝓝 u.val]
      (fun x => A.R x • w) + G • id :=
    (eventually_ne_nhds hu).mono fun _ hx => A.dY_apply hx w
  have h := (hd.smul_const w).add
    ((hd'.clm_apply (hasFDerivAt_const w u.val)).smul (hasFDerivAt_id _))
  rw [← differential hy,he.fderiv_eq]
  simpa using DFunLike.congr_fun h.fderiv v

theorem R_second (u : Directions n) (v w : Ambient n) :
    A.r u * fderiv ℝ (fderiv ℝ A.R) u.val v w =
      2 * fderiv ℝ A.R u.val v * fderiv ℝ A.R u.val w -
        (A.r u)^3 * fderiv ℝ (fderiv ℝ A.dual.K.innerSupportFun) u.val v w := by
  have hu : u.val ≠ 0 := norm_ne_zero_iff.mp (by simp)
  have hc := A.R_smooth u
  have hh := A.dual.support_smooth u
  let g := A.dual.K.innerSupportFun
  let G := fun x => fderiv ℝ g x w
  have he : (fun x => fderiv ℝ A.R x w) =ᶠ[𝓝 u.val] -(A.R * A.R) * G := by
    filter_upwards [eventually_ne_nhds hu] with x hx
    rw [A.R_differential hx,sq]
    rfl
  have hd := (hc.differentiableAt (by simp)).hasFDerivAt
  have hd' := ((hh.fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have d := (hd.mul hd).neg.mul (hd'.clm_apply (hasFDerivAt_const w u.val))
  have da := DFunLike.congr_fun d.fderiv v
  have he' : fderiv ℝ (fderiv ℝ A.R) u.val v w =
      -(A.R u.val * A.R u.val) * fderiv ℝ (fderiv ℝ g) u.val v w +
      fderiv ℝ g u.val w * -(A.R u.val * fderiv ℝ A.R u.val v +
        A.R u.val * fderiv ℝ A.R u.val v) := by
    rw [← differential hc,he.fderiv_eq]
    simpa [g,G,mul_add] using da
  have hR : fderiv ℝ A.R u.val w = -(A.R u.val)^2 * fderiv ℝ g u.val w := by
    rw [A.R_differential hu]; rfl
  rw [he',hR,A.R_eq]
  unfold g
  ring

/-- Since R has degree −1, its spherical Hessian is the restriction
of its ambient Hessian plus r times the round metric. -/
def radialHessian (u : Directions n) (v w : Tangent u) :=
  fderiv ℝ (fderiv ℝ A.R) u.val v.val w.val + A.r u * ⟪v,w⟫

def secondForm (u : Directions n) (v w : Tangent u) :=
  -⟪fderiv ℝ (fderiv ℝ A.Y) u.val v.val w.val,(A.dual.dir u).val⟫

/-- Formula (d) of the Appendix. -/
theorem second_eq (u : Directions n) (v w : Tangent u) :
    A.secondForm u v w = (-A.r u * A.radialHessian u v w +
      2 * ⟪A.radialGrad u,v.val⟫ * ⟪A.radialGrad u,w.val⟫ +
      (A.r u)^2 * ⟪v,w⟫) / A.length u := by
  have hv := Submodule.mem_orthogonal_singleton_iff_inner_left.mp v.property
  have hw := Submodule.mem_orthogonal_singleton_iff_inner_left.mp w.property
  have hu : ⟪u.val,A.radialGrad u⟫ = 0 := (real_inner_comm ..).trans (A.radialGrad_tangent u)
  rw [secondForm,A.dY_second,A.normal_eq,A.dr,A.dr,real_inner_smul_right,radialHessian]
  simp only [inner_add_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,hv,hw,
    real_inner_comm _ (A.radialGrad u),hu,real_inner_self_eq_norm_sq,
    norm_eq_of_mem_sphere]
  ring

theorem dual_radii_eq (u : Directions n) (v w : Tangent u) :
    fderiv ℝ (fderiv ℝ A.dual.K.innerSupportFun) u.val v.val w.val =
      A.length u / (A.r u)^3 * A.secondForm u v w := by
  have hr := A.r_pos u
  have hl := A.length_pos u
  rw [A.second_eq,radialHessian,← A.dr,← A.dr]
  field_simp
  linear_combination A.R_second u v.val w.val

def secondMatrix {u : Directions n} (e : OrthonormalBasis (Fin n) ℝ (Tangent u)) :=
  Matrix.of fun i j => A.secondForm u (e j) (e i)

theorem second_det {u : Directions n} (e : OrthonormalBasis (Fin n) ℝ (Tangent u)) :
    A.dual.S u = (A.length u / (A.r u)^3)^n * (A.secondMatrix e).det := by
  have he : entries e A.dual.K.innerSupportFun =
      (A.length u / (A.r u)^3) • A.secondMatrix e := by
    ext i j
    exact A.dual_radii_eq u (e j) (e i)
  rw [← A.dual.entries_det e,he,Matrix.det_smul,Fintype.card_fin]

end Body
end UnifiedFlow.Polar
