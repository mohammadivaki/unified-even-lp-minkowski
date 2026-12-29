module

public import UnifiedFlow.CurvatureOperator

/-! # Material derivatives of the support and Weingarten operator in Lemma 5 -/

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


open GRW
variable (B u p f) (i j : Fin n) (g : Ambient n → ℝ)

def drift := ∑ a, κ B u a * d (speedField B u p f) u.val (direction B u a) *
  d g u.val (direction B u a)

def hessM := κ B u i * κ B u j * dd g u.val (direction B u i) (direction B u j) +
  ∑ a, H₁ B u a i j * d g u.val (direction B u a)

def opDot := changeOp B u p f 0 i j - drift B u p f (fun x => op B u x i j)

def supportDot := speedAt B u p f - drift B u p f B.s

theorem material_chain {x : ℝ → Directions n} {g : ℝ → Ambient n → ℝ} {a : ℝ}
    (hx : HasDerivWithinAt (fun r => (x r).val) (-gradM B (x t) (speedField B (x t) p f)) D t)
    (hg : ContDiffAt ℝ ∞ g.uncurry (t,(x t).val))
    (ha : HasDerivAt (fun r => g r (x t).val) a t) :
    HasDerivWithinAt (fun r => g r (x r).val) (a - drift B (x t) p f (g t)) D t := by
  have hc := hg.differentiableAt (by simp)
  have he := hc.hasFDerivAt.comp_hasDerivWithinAt (f := fun r => (r,(x r).val)) t
    (HasDerivWithinAt.prodMk ((hasDerivAt_id' t).hasDerivWithinAt) hx)
  apply he.congr_deriv
  rw [ha.unique (has_dt hc),sub_eq_add_neg,dt]
  let v := gradM B (x t) (speedField B (x t) p f)
  rw [show (1,-v) = ((1:ℝ),(0:Ambient n)) + (0,-v) by simp,map_add,← has_dx hc]
  simp [dx,v,gradM,map_sum,drift,d]

theorem fixed_evolution (h : Hom B.s) (hs : B.Strict) :
    changeOp B u p f 0 i j =
      -dd (EvolutionTensor.velocity B u n p f 0) u.val (direction B u i) (direction B u j) /
        (B.radii u i * B.radii u j) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ k =>
    rw [speed_hessian B u k p f i j h]
    exact (inverse_identity B u (k+1) p f i j h hs 0).symm

theorem compact_evolution (h : Hom B.s) (hs : B.Strict) :
    opDot B u p f i j = -hessM B u i j (speedField B u p f) -
      speedAt B u p f * (κ B u i * κ B u j * (if i = j then 1 else 0)) := by
  have he : drift B u p f (fun x => op B u x i j) =
      ∑ a, H₁ B u a i j * d (speedField B u p f) u.val (direction B u a) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [d_entry _ ((op_c B u h hs).differentiableAt (by simp)),H₁,V₁]
    ring
  rw [opDot,fixed_evolution B u p f i j h hs,he,hessM,velocity_zero,
    dd_mul _ _ (norm_c u) (speed_c B u p f),dd_norm,d_norm,d_norm,norm_eq_of_mem_sphere]
  change -(_ * speedField B u p f u.val + _ + _) / _ - _ = _
  rw [show speedField B u p f u.val = _ from (rfl : _ = speedAt B u p f)]
  unfold κ
  ring

variable {B p f} [Nonempty (Fin n)]
namespace Data
variable (H : Data D p f Y ν s t B)
include H

theorem fixed_time :
    HasDerivAt (fun r => component B u s i j r u.val) (changeOp B u p f 0 i j) t := by
  let V : Newton.Mat n := fun a b => dd (EvolutionTensor.velocity B u n p f 0)
    u.val (direction B u a) (direction B u b)
  have he : HasDerivAt (fun r => spatial B u s r u.val) V t := by
    refine hasDerivAt_pi.mpr fun a => hasDerivAt_pi.mpr fun b => ?_
    have hc := H.geom.smooth _ H.atTime u
    have hd := ((has_dt ((smooth_dx (smooth_dx hc)).differentiableAt
      (by simp))).clm_apply (hasDerivAt_const _ (direction B u a))).clm_apply
        (hasDerivAt_const _ (direction B u b))
    simp only [map_zero,add_zero,dt_dx_dx hc] at hd
    simp only [spatial_at,V,← dd_congr _ _ (H.velocity_germ u)]
    exact hd
  rw [fixed_evolution B u p f i j H.hom H.strict]
  exact inverse_time he (H.strict u) (H.spatial_diag u) i j

theorem operator_time (y : Sphere n) :
    HasDerivWithinAt (fun r => component B (ν t y) s i j r (ν r y).val)
      (opDot B (ν t y) p f i j) D t := by
  let u := ν t y
  have he : component B u s i j t =ᶠ[𝓝 u.val] fun z => op B u z i j := by
    filter_upwards [H.operator_germ u] with z hz
    exact congrFun (congrFun hz i) j
  have hd := material_chain B p f (x:=fun r => ν r y) (H.normal y)
    (H.smooth_component u i j) (H.fixed_time u i j)
  apply hd.congr_deriv
  simp only [opDot,drift,d,u] at *
  rw [he.fderiv_eq]

theorem support_time (y : Sphere n) :
    HasDerivWithinAt (fun r => Motion.support Y r (ν r y)) (supportDot B (ν t y) p f) D t := by
  have hd := material_chain B p f (x:=fun r => ν r y) (H.normal y)
    (H.geom.smooth _ H.atTime (ν t y))
    (has_dt ((H.geom.smooth _ H.atTime (ν t y)).differentiableAt (by simp)))
  rw [H.speed_eq] at hd
  rw [supportDot,H.graph]
  exact hd.congr (fun _ hr => (H.values _ hr _).symm) (H.values _ H.atTime _).symm

end Data

end UnifiedFlow.Material
