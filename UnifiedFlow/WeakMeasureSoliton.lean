module

public import UnifiedFlow.WeakMeasure
public import UnifiedFlow.Vendor.PaperLib.Geometry.Convex.CentroaffineSupport.PolarDuality
import ChristoffelMinkowski.Moment

/-! # The pointwise equation after regularity in Section 4.1 -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory ConvexBody
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow

namespace UnifiedFlow.WeakMeasure

variable {n : ℕ} {p c a b : ℝ} {φ : Profile n}
    {B : ℕ → ConvexBody (Ambient n)} {K : ConvexBody (Ambient n)}


open ChristoffelMinkowski.Introduction

/-- At top order the normalization of the mixed area measure is trivial. -/
theorem density_eq (K : ConvexBody (Ambient n)) (u : Sphere n) :
    Area.density n K u = (K.gaussCurvature u)⁻¹ := by
  rw [gaussCurvature_def,inv_inv,← LinearMap.mixedDiscriminant_const,Area.density]
  congr 1
  funext j
  change tangentialHessian (if j.val < n then K else closedUnitBall (Ambient n)).innerSupportFun
    u.val = _
  have hj : j.val < n := j.isLt.trans_eq (finrank_orth_span_sphere (Nat.succ_pos n) u)
  rw [ite_eq_left hj]

theorem density (hS : K.IsSmoothStrictlyConvex) :
    HasDensity n (fun u => K.innerSupportFun u.val) (fun u => (K.gaussCurvature u)⁻¹) := by
  intro u
  obtain ⟨r,hr,he⟩ := Area.prescribed hS.isC2Plus (le_refl n) u
  refine ⟨r,hr,?_⟩
  dsimp only at he ⊢
  rw [sigma,he,density_eq,Nat.choose_self,Nat.cast_one,one_mul,div_one]

theorem lift (hS : K.IsSmoothStrictlyConvex) :
    ∃ x : Spherical.Space n, ⇑(Spherical.Space.S n x) = fun u => K.innerSupportFun u.val := by
  let g : C(Sphere n, ℝ) :=
    ⟨fun u => K.innerSupportFun u.val,Convex.continuous_innerSupportFun_sphere K⟩
  have hs : Newton.Smooth K.innerSupportFun := fun u =>
    hS.contDiffOn.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds
      (show u.val ≠ 0 from norm_ne_zero_iff.mp (by simp)))
  obtain ⟨x,hx⟩ := Spherical.Space.lift g (extend_smooth_of_smooth hs (fun _ => rfl))
  exact ⟨x,by rw [hx]; rfl⟩

theorem soliton (_hn : 0 < n) (hK : (0 : Ambient n) ∈ interior (K : Set (Ambient n)))
    (hS : K.IsSmoothStrictlyConvex) (hφ : ∀ u, 0 < φ u) (hc : 0 < c)
    (hG : ∀ u : Sphere n, K.gaussCurvature u = (c / φ u)⁻¹ * K.innerSupportFun u.val ^ (1-p)) :
    (∃ x : Spherical.Space n, ⇑(Spherical.Space.S n x) = fun u => K.innerSupportFun u.val) ∧
      Soliton n p φ (fun u => K.innerSupportFun u.val) c := by
  have hh (u : Sphere n) : 0 < K.innerSupportFun u.val := (K.innerSupportFun_pos_iff hK).mpr
    (norm_ne_zero_iff.mp (by simp))
  refine ⟨lift hS,hh,hc,_,density hS,fun u => ?_⟩
  dsimp only
  rw [RadiiFlow.rate,hG,mul_inv,inv_inv]
  have hpos := Real.rpow_pos_of_pos (hh u) (1-p)
  field_simp [hφ u]
  exact div_self (hφ u).ne'

end UnifiedFlow.WeakMeasure
