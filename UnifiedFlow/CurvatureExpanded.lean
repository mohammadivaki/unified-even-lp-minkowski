module

public import UnifiedFlow.CurvatureDiffusion

/-! # The expanded Weingarten equation in Lemma 5 -/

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

def dPsi := κ B u i * d (Θ B p f) u.val (direction B u i)

def cubic := Θ B p f u.val / K B u ^ 2 * d2K B u i j -
  2 * Θ B p f u.val / K B u ^ 3 * dK B u i * dK B u j +
  (K B u ^ 2)⁻¹ * dK B u j * dPsi B u p f i +
  (K B u ^ 2)⁻¹ * dPsi B u p f j * dK B u i

def expanded :=
  diffusion B u p f (fun x => op B u x i j) + zeroOrder B u p f * invR B u i j -
    ((n:ℝ)+1) * (Θ B p f u.val / K B u) * contraction B u i j +
    cubic B u p f i j - (K B u)⁻¹ * hessM B u i j (Θ B p f)

def hessianTerm :=
  σ B u n u.val * κ B u i * κ B u j *
    dd (Θ B p f) u.val (direction B u i) (direction B u j)

def inverseTerms :=
  Θ B p f u.val * (2 * extra B u n i j + EvolutionTensor.quadratic B u n i j) /
    (B.radii u i * B.radii u j) +
    terms B u n p f i j / (B.radii u i * B.radii u j)

theorem cubic_eq (h : Hom B.s) (hs : B.Strict) :
    cubic B u p f i j - hessianTerm B u p f i j = - inverseTerms B u p f i j := by
  rw [cubic,d2K_eq B u i j h hs,dK_eq B u i h hs,dK_eq B u j h hs,dPsi,dPsi,
    hessianTerm,inverseTerms,Material.extra_eq B u i j h hs,Material.quadratic_eq B u i j h hs,
    terms,d_sigma B u i h hs,d_sigma B u j h hs,sigma_K B u h]
  rw [show B.radii u i * B.radii u j = (κ B u i * κ B u j)⁻¹ by simp [κ,mul_comm]]
  have hK := K_pos B u hs
  field_simp
  ring

theorem reaction_eq (h : Hom B.s) (hs : B.Strict) :
    inverseReaction B u n p f i j 0 =
      zeroOrder B u p f * invR B u i j -
      ((n:ℝ)+1) * (Θ B p f u.val / K B u) * contraction B u i j -
      inverseTerms B u p f i j := by
  have ht : linear B u n 1 = σ B u n u.val * GRW.trace B u := by
    rw [linear_eq B u h hs,top_first (hs u)]
    simp [GRW.trace,κ]
  rw [inverseReaction,skew_zero,ht,zero_eq B u p f h hs,← speed_eq B u p f h,
    speedAt,inverseTerms]
  ring

theorem expanded_evolution (h : Hom B.s) (hs : B.Strict) :
    opDot B u p f i j = expanded B u p f i j := by
  have hl := diffusion_op B u p f i j h hs
  have he := cubic_eq B u p f i j h hs
  rw [hessianTerm] at he
  rw [opDot,changeOp,reaction_eq B u p f i j h hs,expanded]
  linear_combination -hl - he

theorem Data.expanded_time {B p f} [Nonempty (Fin n)]
    (H : Data D p f Y ν s t B) (y : Sphere n) :
    HasDerivWithinAt (fun r => component B (ν t y) s i j r (ν r y).val)
      (expanded B (ν t y) p f i j) D t := by
  rw [← expanded_evolution B _ p f i j H.hom H.strict]
  exact H.operator_time i j y

end UnifiedFlow.Material
