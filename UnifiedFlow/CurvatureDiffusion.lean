module

public import UnifiedFlow.CurvatureDet

/-! # The principal part of the material evolution in Lemma 5 -/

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

def diffusion :=
  Θ B p f u.val / K B u ^ 2 * ∑ a, cof B u a * hessM B u a a g

def zeroOrder :=
  Θ B p f u.val / K B u ^ 2 * ∑ a, cof B u a * κ B u a ^ 2

def normalLap := ∑ a, κ B u a * dd g u.val (direction B u a) (direction B u a)

def firstOrder := ∑ a, κ B u a * d (Θ B p f) u.val (direction B u a) *
  d g u.val (direction B u a)

def curvatureDrift := ∑ a, κ B u a * grad B u a * d g u.val (direction B u a)

theorem speed_eq (h : Hom B.s) : speedAt B u p f = Θ B p f u.val / K B u := by
  rw [speedAt,sigma_K B u h,div_eq_mul_inv]

theorem zero_eq (h : Hom B.s) (hs : B.Strict) :
    zeroOrder B u p f = speedAt B u p f * GRW.trace B u := by
  rw [zeroOrder,GRW.trace,speed_eq B u p f h,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [cof_eq B u a hs]
  have hK := K_pos B u hs
  have ha := k_pos B u a hs
  field_simp

theorem drift_eq (h : Hom B.s) (hs : B.Strict) :
    drift B u p f g = σ B u n u.val * firstOrder B u p f g +
      speedAt B u p f * curvatureDrift B u g := by
  rw [drift,firstOrder,curvatureDrift,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold speedField
  rw [d_mul _ ((Θ_c B u p f).differentiableAt (by simp))
    ((σ_c B u n).differentiableAt (by simp)),d_sigma B u a h hs,speedAt]
  ring

theorem trace_hess (h : Hom B.s) (hs : B.Strict) :
    (∑ a, hessM B u a a g / κ B u a) =
      normalLap B u g - curvatureDrift B u g := by
  have he (a) : hessM B u a a g / κ B u a =
      κ B u a * dd g u.val (direction B u a) (direction B u a) +
      ∑ b, H₁ B u b a a / κ B u a * d g u.val (direction B u b) := by
    rw [hessM,add_div,Finset.sum_div]
    congr 1
    · have ha := k_pos B u a hs
      field_simp
    · exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [he,Finset.sum_add_distrib]
  rw [Finset.sum_comm,normalLap,curvatureDrift,sub_eq_add_neg,← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.sum_mul]
  change GRW.S (κ B u) (row (H₁ B u) b) * _ = _
  rw [S_eq B u b h hs]
  ring

theorem diffusion_eq (h : Hom B.s) (hs : B.Strict) :
    diffusion B u p f g = speedAt B u p f * normalLap B u g -
      drift B u p f g + σ B u n u.val * firstOrder B u p f g := by
  have he : diffusion B u p f g = speedAt B u p f * ∑ a, hessM B u a a g / κ B u a := by
    rw [diffusion,speed_eq B u p f h,Finset.mul_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [cof_eq B u a hs]
    have hK := K_pos B u hs
    have ha := k_pos B u a hs
    field_simp
  rw [he,trace_hess B u g h hs,drift_eq B u p f g h hs]
  ring

theorem lap_op (h : Hom B.s) (hs : B.Strict) :
    speedAt B u p f * normalLap B u (fun x => op B u x i j) =
      EvolutionTensor.L B u n p f i j (op B u) := by
  rw [EvolutionTensor.L,lap,linear_eq B u h hs,top_first (hs u),speedAt,mul_assoc]
  simp [normalLap,dd_entry _ _ (op_c B u h hs),κ,div_eq_mul_inv,mul_comm]

theorem first_op (h : Hom B.s) (hs : B.Strict) :
    hessM B u i j (Θ B p f) = κ B u i * κ B u j *
      dd (Θ B p f) u.val (direction B u i) (direction B u j) +
      firstOrder B u p f (fun x => op B u x i j) := by
  rw [hessM,firstOrder]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [d_entry _ ((op_c B u h hs).differentiableAt (by simp)),H₁,V₁]
  ring

theorem diffusion_op (h : Hom B.s) (hs : B.Strict) :
    diffusion B u p f (fun x => op B u x i j) -
      (K B u)⁻¹ * hessM B u i j (Θ B p f) =
    EvolutionTensor.L B u n p f i j (op B u) - drift B u p f (fun x => op B u x i j) -
      σ B u n u.val * κ B u i * κ B u j *
        dd (Θ B p f) u.val (direction B u i) (direction B u j) := by
  rw [diffusion_eq B u p f _ h hs,lap_op B u p f i j h hs,first_op B u p f i j h hs,
    sigma_K B u h]
  ring

end UnifiedFlow.Material
