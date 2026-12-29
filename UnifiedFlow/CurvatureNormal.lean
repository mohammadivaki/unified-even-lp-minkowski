module

public import UnifiedFlow.CurvatureMotion

/-! # The evolution of the normal in Lemma 5 -/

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
variable (B u p f) (g : Ambient n → ℝ) (i : Fin n)

def speedField (x : Ambient n) := Θ B p f x * σ B u n x

def gradM := ∑ a, (κ B u a * d g u.val (direction B u a)) • direction B u a

theorem speed_c : ContDiffAt ℝ ∞ (speedField B u p f) u.val :=
  (Θ_c B u p f).mul (σ_c B u n)

theorem velocity_zero :
    EvolutionTensor.velocity B u n p f 0 = fun x => ‖x‖ * speedField B u p f x := by
  ext
  simp [EvolutionTensor.velocity,speedField]

theorem d_velocity :
    d (EvolutionTensor.velocity B u n p f 0) u.val (direction B u i) =
      d (speedField B u p f) u.val (direction B u i) := by
  rw [velocity_zero,d_mul _ ((norm_c u).differentiableAt (by simp))
    ((speed_c B u p f).differentiableAt (by simp)),d_norm]
  simp

theorem G_component (r : ℝ) :
    ⟪G s r u.val,direction B u i⟫ = d (s r) u.val (direction B u i) := by
  simp [G,inverseGauss,inner_add_left,inner_sub_left,real_inner_smul_left,
    InnerProductSpace.toDual_symm_apply,Newton.perpendicular,d]

variable {B p f} [Nonempty (Fin n)]
namespace Data
variable (H : Data D p f Y ν s t B)
include H

theorem dt_G_component :
    ⟪dt (G s) t u.val,direction B u i⟫ =
      d (speedField B u p f) u.val (direction B u i) := by
  have hc := H.geom.smooth _ H.atTime u
  have ha := (has_dt ((H.geom.smooth_G H.atTime u).differentiableAt (by simp))).inner ℝ
    (hasDerivAt_const _ (direction B u i))
  have hb := (has_dt ((smooth_dx hc).differentiableAt (by simp))).clm_apply
    (hasDerivAt_const _ (direction B u i))
  simp only [inner_zero_right,zero_add,G_component] at ha
  simp only [map_zero,add_zero,dt_dx (hc.of_le (by simp))] at hb
  rw [← d_velocity,d,← (H.velocity_germ u).fderiv_eq]
  exact ha.unique hb

theorem field_component :
    ⟪direction B u i,LabelFlow.field s t u.val⟫ =
      -(κ B u i * d (speedField B u p f) u.val (direction B u i)) := by
  let v : Tangent u := ⟨_,Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    (field_tangent s t u.val)⟩
  have hb := B.dGauss_component u v i
  change ⟪direction B u i, fderiv ℝ B.gauss u.val v.val⟫ =
    B.radii u i * ⟪direction B u i,v.val⟫ at hb
  rw [← gauss_eq H.graph] at hb
  have he := congrArg (fun w => ⟪direction B u i,w⟫) (H.geom.cancel H.atTime u)
  dsimp only [dx] at he
  rw [inner_add_right,hb,real_inner_comm (dt _ _ _) _,H.dt_G_component u i,
    real_inner_smul_right,real_inner_comm u.val _,Newton.perpendicular,mul_zero] at he
  rw [κ,inv_mul_eq_div,← neg_div,eq_div_iff (H.strict u i).ne',mul_comm]
  exact eq_neg_of_add_eq_zero_right he

theorem field_eq : LabelFlow.field s t u.val = -gradM B u (speedField B u p f) := by
  let v : Tangent u := ⟨_,Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    (field_tangent s t u.val)⟩
  have he := congrArg Subtype.val ((Newton.basis B u).sum_repr' v)
  simp only [Submodule.coe_sum,Submodule.coe_smul_of_tower] at he
  rw [gradM,← Finset.sum_neg_distrib]
  refine he.symm.trans (Finset.sum_congr rfl fun a _ => ?_)
  rw [← neg_smul]
  exact congrArg (fun c => c • direction B u a) (H.field_component u a)

theorem normal (y : Sphere n) :
    HasDerivWithinAt (fun r => (ν r y).val)
      (-gradM B (ν t y) (speedField B (ν t y) p f)) D t := by
  rw [← H.field_eq (ν t y)]
  exact (H.sol.components H.window le_rfl H.geom H.values H.atTime y).2

end Data

end UnifiedFlow.Material
