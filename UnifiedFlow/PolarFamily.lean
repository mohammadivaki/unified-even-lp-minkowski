module

public import UnifiedFlow.PolarBody
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! # The radial parametrization on a time interval

Write H for the homogeneous support function. We invert
(t,x) ↦ (t,H(t,x) D H(t,x)) locally. Its second component is a
positive multiple of the point at which the outer normal is x/‖x‖. -/

@[expose] public section
noncomputable section

open Set Metric Real ConvexBody Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical ChristoffelMinkowski.Introduction
open RadiiFlow

namespace UnifiedFlow.Polar

variable {n : ℕ} {D : Set ℝ} {t : ℝ}

structure Family (n : ℕ) (D : Set ℝ) where
  B : ℝ → Body n
  F : ℝ → Ambient n → ℝ
  agrees : ∀ t ∈ D, F t = (B t).K.innerSupportFun
  smooth : ∀ t ∈ D, ∀ u : Directions n, ContDiffAt ℝ ∞ F.uncurry (t,u.val)

namespace Family

theorem of_geometry (hn : 0 < n) (hD : 0 ∈ D) {s : ℝ → Ambient n → ℝ}
    (hs : Motion.Geometry D s) :
    ∃ P : Family n D, ∀ t ∈ D, ∀ u : Sphere n, (P.B t).h u = s t u.val := by
  classical
  have h (t) (ht : t ∈ D) : ∃ A : Body n, ∀ u : Sphere n, A.h u = s t u.val := by
    obtain ⟨B,hB,hb⟩ := hs.model ht
    have hc : (supportBody B).IsSmoothStrictlyConvex := by
      rw [isSmoothStrictlyConvex_def]
      refine ⟨?_,supportBody_isC2Plus B hb⟩
      rw [supportBody_homogeneous B hb]
      exact fun _ hx => (Spherical.Cone.smooth B hx).contDiffWithinAt
    refine ⟨⟨supportBody B,hn,supportBody_inside B,hc⟩,fun u => ?_⟩
    exact (supportBody_sphere B hb u).trans (congrFun hB _)
  let A (t : ℝ) := if ht : t ∈ D then (h t ht).choose else (h 0 hD).choose
  have he (t) (ht : t ∈ D) : ∀ u : Sphere n, (A t).h u = s t u.val := by
    unfold A
    rw [dite_eq_left ht]
    exact (h t ht).choose_spec
  let F (t : ℝ) := rawExtend (fun u : Directions n => s t u.val)
  refine ⟨⟨A,F,?_,fun t ht u => rawExtend_smooth (hs.smooth _ ht u)⟩,he⟩
  intro t ht
  funext x
  by_cases hx : x = 0
  · simp [hx,F,rawExtend,innerSupportFun_zero]
  let u : Directions n := ⟨‖x‖⁻¹ • x,by simp [norm_smul,hx]⟩
  have hu : ‖x‖ • u.val = x := smul_inv_smul₀ (norm_ne_zero_iff.mpr hx) _
  rw [show F t x = ‖x‖ * s t u.val from dite_eq_right hx,← he t ht u,Body.h,
    ← innerSupportFun_smul_of_nonneg _ _ (norm_nonneg x),hu]

variable (P : Family n D)

def h (t : ℝ) := (P.B t).h
def S (t : ℝ) := (P.B t).S
def star (t : ℝ) := (P.B t).dual.h
def density (t : ℝ) := (P.B t).dual.S
def normal (t : ℝ) := (P.B t).dual.dir
def radius (t : ℝ) := (P.B t).r

def Q (t : ℝ) (x : Ambient n) := P.F t x • gradient (P.F t) x
def chart (z : ℝ × Ambient n) := (z.1,P.Q z.1 z.2)

theorem smooth_chart (ht : t ∈ D) (v : Directions n) :
    ContDiffAt ℝ ∞ P.chart (t,v.val) := by
  have h := P.smooth t ht v
  let L := (toDual ℝ (Ambient n)).symm.toContinuousLinearEquiv
  exact contDiffAt_fst.prodMk (h.smul (L.contDiff.contDiffAt.comp _ (Newton.smooth_spatial_fderiv h)))

theorem Q_injective (ht : t ∈ D) (v : Directions n) :
    Function.Injective (fderiv ℝ (P.Q t) v.val) := by
  let L := (fderiv ℝ (P.Q t) v.val).toLinearMap
  have hdet : 0 < LinearMap.det L := by
    unfold L Q
    rw [P.agrees _ ht,(P.B t).smooth.isC2Plus.det_fderiv_innerSupportFun_smul_gradient v]
    exact div_pos (pow_pos ((P.B t).h_pos v) _) ((P.B t).smooth.isC2Plus.gaussCurvature_pos v)
  have he := (LinearMap.isUnit_iff_isUnit_det L).mpr (isUnit_iff_ne_zero.mpr hdet.ne')
  exact ((Module.End.isUnit_iff L).mp he).1

theorem chart_injective (ht : t ∈ D) (v : Directions n) :
    Function.Injective (fderiv ℝ P.chart (t,v.val)) := by
  let L := fderiv ℝ P.chart (t,v.val)
  have hd : HasFDerivAt P.chart L (t,v.val) :=
    ((P.smooth_chart ht v).differentiableAt (by simp)).hasFDerivAt
  have hf : HasFDerivAt (fun p : ℝ × Ambient n => (P.chart p).1)
      (ContinuousLinearMap.fst ℝ ℝ (Ambient n)) (t,v.val) := hasFDerivAt_fst
  change Function.Injective L.toLinearMap
  refine LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
  rintro ⟨a,w⟩ hw
  change L (a,w) = 0 at hw
  have ha : a = 0 := by
    have hh : (L (a,w)).1 = a := DFunLike.congr_fun (hd.fst.unique hf) (a,w)
    rw [hw] at hh
    exact hh.symm
  subst a
  suffices w = 0 by rw [this]; rfl
  have hc := hd.snd.comp (f:=fun y => (t,y)) v.val
    ((hasFDerivAt_const t v.val).prodMk (hasFDerivAt_id _))
  apply P.Q_injective ht v
  rw [map_zero,show fderiv ℝ (P.Q t) v.val = _ from hc.fderiv]
  change (L (0,w)).2 = 0
  rw [hw]; rfl

theorem chart_inverse (ht : t ∈ D) (v : Directions n) :
    ∃ V : ℝ × Ambient n → ℝ × Ambient n,
      ContDiffAt ℝ ∞ V (P.chart (t,v.val)) ∧ V (P.chart (t,v.val)) = (t,v.val) ∧
      ∀ᶠ z in 𝓝 (P.chart (t,v.val)), P.chart (V z) = z := by
  let L := fderiv ℝ P.chart (t,v.val)
  have hb : Function.Bijective L.toLinearMap :=
    ⟨P.chart_injective ht v,LinearMap.injective_iff_surjective.mp (P.chart_injective ht v)⟩
  let e := (LinearEquiv.ofBijective L.toLinearMap hb).toContinuousLinearEquiv
  have hs := P.smooth_chart ht v
  have hd : HasFDerivAt P.chart (e : ℝ × Ambient n →L[ℝ] ℝ × Ambient n) (t,v.val) :=
    (hs.differentiableAt (by simp)).hasFDerivAt
  have hn : (∞:ℕ∞ω) ≠ 0 := by simp
  exact ⟨hs.localInverse hd hn,hs.to_localInverse hd hn,hs.localInverse_apply_image hd hn,
    (hs.hasStrictFDerivAt hd hn).eventually_right_inverse⟩

end Family
end UnifiedFlow.Polar
