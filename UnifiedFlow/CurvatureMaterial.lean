module

public import UnifiedFlow.CurvatureExpanded
public import UnifiedFlow.CurvatureSupport

/-! # Lemma 5. All three material evolution equations -/

@[expose] public section
noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open RadiiFlow RadiiFlow.Motion RadiiFlow.Parabolic RadiiFlow.EvolutionTensor
open Spherical.Newton Homotopy LabelFlow Spherical.Space Continuation

namespace UnifiedFlow.Material

variable {n : ℕ} {B : Body n} {u : Directions n} {p : ℝ} {f : Spherical.Space n}
    {D : Set ℝ} {t : ℝ} {Y : ℝ → Surface n}
    {ν : ℝ → Sphere n → Sphere n} {s : ℝ → Ambient n → ℝ}

open GRW Pinching Estimates Estimates.Least RadiiFlow.Gauss GuanMa GuanMa.Parallel

variable (B u p f) (i j : Fin n) (g : Ambient n → ℝ)

def gaussCurvature := matrixPk n ∘ op B u

def chartSpeed (x : Ambient n) := Θ B p f x / gaussCurvature B u x

theorem gauss_at (h : Hom B.s) (hs : B.Strict) :
    gaussCurvature B u u.val = K B u := by
  rw [gaussCurvature,Function.comp_apply,op_initial B u h hs,matrixPk_diag]
  rfl

theorem gauss_deriv (h : Hom B.s) (hs : B.Strict) :
    κ B u i * d (gaussCurvature B u) u.val (direction B u i) = dK B u i := by
  have he : H₁ B u i = κ B u i • V₁ B u i := rfl
  rw [gaussCurvature,d,fderiv_comp _ ((matrixPk_smooth n).differentiable (by simp) _)
    ((op_c B u h hs).differentiableAt (by simp)),ContinuousLinearMap.comp_apply,
    op_initial B u h hs,dK,he,d,map_smul,smul_eq_mul]
  rfl

theorem chart_germ [Nonempty (Fin n)] (h : Hom B.s) (hs : B.Strict) :
    chartSpeed B u p f =ᶠ[𝓝 u.val] speedField B u p f := by
  filter_upwards [regular_near u] with x hx
  have hp := EvolutionTensor.principal B u hx.1 h hx.2
  have hi := inverse_principal hp (hs _)
  rw [chartSpeed,gaussCurvature,Function.comp_apply,GRW.op,Function.comp_apply,hi.matrixPk_eq,
    speedField,EvolutionTensor.σ,hp.matrixPk_eq,pk_top,pk_top]
  simp [div_eq_mul_inv]

theorem chart_gradient [Nonempty (Fin n)] (h : Hom B.s) (hs : B.Strict) :
    gradM B u (chartSpeed B u p f) = gradM B u (speedField B u p f) := by
  simp only [gradM,d,(chart_germ B u p f h hs).fderiv_eq]

theorem chart_hessian [Nonempty (Fin n)] (h : Hom B.s) (hs : B.Strict) :
    hessM B u i j (chartSpeed B u p f) = hessM B u i j (speedField B u p f) := by
  simp only [hessM,d,dd_congr _ _ (chart_germ B u p f h hs),(chart_germ B u p f h hs).fderiv_eq]

theorem compact_eq [Nonempty (Fin n)] (h : Hom B.s) (hs : B.Strict) :
    expanded B u p f i j = -hessM B u i j (chartSpeed B u p f) -
      (Θ B p f u.val / K B u) * contraction B u i j := by
  rw [← expanded_evolution B u p f i j h hs,compact_evolution B u p f i j h hs,
    chart_hessian B u p f i j h hs,speed_eq B u p f h,contraction_eq B u i j hs]
  simp only [δ,κ]
  ring

variable {B u p f}

theorem Data.theta (H : Data D p f Y ν s t B) (v : Directions n) :
    Θ B p f v.val = Spherical.Space.S n f v * Motion.support Y t v ^ (2 - p) := by
  rw [Θ,show Continuation.unit v.val = v.val by simp [Continuation.unit],
    H.graph,H.values _ H.atTime,Estimates.Spatial.extSupport,extend_dir]

theorem Data.shape_at (H : Data D p f Y ν s t B) (v : Directions n) :
    operator B v s t v.val = diag (κ B v) := by
  rw [(H.operator_germ v).eq_of_nhds,op_initial B v H.hom H.strict]

theorem Data.motion_h (H : Data D p f Y ν s t B) (y : Sphere n) :
    Motion.support Y t (ν t y) = ⟪Y t y,(ν t y).val⟫ := by
  rw [H.position y,gauss_inner,H.values _ H.atTime]

/-- At each label take a principal orthonormal frame. Transport it along
the radial geodesics of the normal sphere. The matrix in this chart
has the actual principal curvatures of the motion as eigenvalues. -/
theorem lemma_5 [Nonempty (Fin n)] (hy : Solves n p (Spherical.Space.S n f) D Y ν)
    (hD : Window D) (ht : t ∈ D) :
    ∃ s B, Data D p f Y ν s t B ∧ ∀ y : Sphere n, let v := ν t y
      PrincipalRadii (Motion.support Y t) v (B.radii v) ∧
      operator B v s t v.val = diag (κ B v) ∧
      (∀ r ∈ D, ∀ w : Directions n, 0 < regular v w.val →
        ∃ R, PrincipalRadii (Motion.support Y r) w R ∧
          PrincipalMatrix R⁻¹ (operator B v s r w.val)) ∧
      Motion.support Y t v = ⟪Y t y,v.val⟫ ∧
      Θ B p f v.val = Spherical.Space.S n f v * Motion.support Y t v ^ (2 - p) ∧
      HasDerivWithinAt (fun r => (ν r y).val) (-gradM B v (chartSpeed B v p f)) D t ∧
      (∀ i j, HasDerivWithinAt (fun r => component B v s i j r (ν r y).val)
        (-hessM B v i j (chartSpeed B v p f) -
          (Θ B p f v.val / K B v) * contraction B v i j) D t ∧
        HasDerivWithinAt (fun r => component B v s i j r (ν r y).val)
          (expanded B v p f i j) D t) ∧
      HasDerivWithinAt (fun r => Motion.support Y r (ν r y))
        (diffusion B v p f (sphericalSupport B) + Motion.support Y t v * zeroOrder B v p f -
          ((n:ℝ)-1) * (Θ B p f v.val / K B v) -
          (K B v)⁻¹ * ⟪Y t y,gradM B v (Θ B p f)⟫) D t := by
  obtain ⟨s,B,H⟩ := data_exists hy hD ht
  refine ⟨s,B,H,fun y => ⟨H.radii _,H.shape_at _,H.operator_principal _,H.motion_h y,H.theta _,
    ?_,fun i j => ⟨?_,H.expanded_time i j y⟩,H.expanded_support y⟩⟩
  · rw [chart_gradient B _ p f H.hom H.strict]
    exact H.normal y
  · rw [← compact_eq B _ p f i j H.hom H.strict]
    exact H.expanded_time i j y

end UnifiedFlow.Material
