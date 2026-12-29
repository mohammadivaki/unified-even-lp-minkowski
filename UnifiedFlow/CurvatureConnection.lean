module

public import UnifiedFlow.CurvatureMaterial

/-! # The induced Hessian in a parallel frame -/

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

def angularDerivative (a : Fin n) (r : ℝ) :=
  d g (curve B u i r) (vector B u i a r)

def physicalDerivative (r : ℝ) :=
  ∑ a, inverse (pathMatrix B u i r) j a * angularDerivative B u i g a r

theorem physical_path (hs : B.Strict) :
    HasDerivAt (fun r : ℝ => B.gauss (curve B u i (κ B u i * r))) (direction B u i) 0 := by
  have hc : ContDiffAt ℝ ∞ B.gauss (curve B u i 0) := by
    rw [curve_zero]
    exact B.gauss_smooth _
  have hp : HasDerivAt (curve B u i) (direction B u i) 0 := point_deriv B u i
  have he := (hc.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hp
  have hv : fderiv ℝ B.gauss u.val (direction B u i) = B.radii u i • direction B u i :=
    congrArg Subtype.val (B.dGauss_eigen u i)
  have ht := ((hasDerivAt_id' (0:ℝ)).const_mul (κ B u i))
  have hz : HasDerivAt (B.gauss ∘ curve B u i)
      (B.radii u i • direction B u i) (κ B u i * 0) := by
    simpa only [curve_zero,hv,mul_zero] using he
  simpa only [Function.comp_def,mul_one,smul_smul,κ,inv_mul_cancel₀ (hs u i).ne',one_smul]
    using hz.scomp 0 ht

theorem angular_derivative (a : Fin n) (hc : ContDiffAt ℝ ∞ g u.val)
    (hr : ∀ l : ℝ, 0 < l → g (l • u.val) = g u.val) :
    HasDerivAt (angularDerivative B u i g a)
      (dd g u.val (direction B u i) (direction B u a)) 0 := by
  have h₁ : HasDerivAt (fun l : ℝ => l • u.val) u.val 1 := by
    simpa using (hasDerivAt_id' (1:ℝ)).smul_const u.val
  have h₂ : HasFDerivAt g (fderiv ℝ g u.val) ((1:ℝ) • u.val) := by
    simpa using (hc.differentiableAt (by simp)).hasFDerivAt
  have h₃ : fderiv ℝ g u.val u.val = 0 := (h₂.comp_hasDerivAt 1 h₁).unique
    ((hasDerivAt_const _ _).congr_of_eventuallyEq
      ((lt_mem_nhds zero_lt_one).mono fun _ hs => hr _ hs))
  have hp : HasDerivAt (curve B u i) (direction B u i) 0 := point_deriv B u i
  have hd : DifferentiableAt ℝ (fderiv ℝ g) (curve B u i 0) := by
    rw [curve_zero]
    exact (hc.fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)
  have he := (hd.hasFDerivAt.comp_hasDerivAt 0 hp).clm_apply (vector_deriv B u i a)
  apply he.congr_deriv
  simp [curve_zero,h₃,dd]

theorem path_op (a : Fin n) (h : Hom B.s) (hs : B.Strict) :
    HasDerivAt (fun r => inverse (pathMatrix B u i r) j a) (V₁ B u i j a) 0 := by
  have hp : HasDerivAt (curve B u i) (direction B u i) 0 := point_deriv B u i
  have hd : DifferentiableAt ℝ (op B u) (curve B u i 0) := by
    rw [curve_zero]
    exact (op_c B u h hs).differentiableAt (by simp)
  have he := hasDerivAt_pi.mp (hasDerivAt_pi.mp
    (hd.hasFDerivAt.comp_hasDerivAt 0 hp) j) a
  rw [curve_zero] at he
  apply he.congr_of_eventuallyEq
  filter_upwards [shape_circle B u i h] with r hr
  rw [← hr]
  rfl

/-- Differentiate the gradient in the parallel frame at unit speed
on the hypersurface. The same calculation applies to each component
of the Weingarten operator along its corresponding great circle. -/
theorem hessM_derivative (h : Hom B.s) (hs : B.Strict) (hc : ContDiffAt ℝ ∞ g u.val)
    (hr : ∀ l : ℝ, 0 < l → g (l • u.val) = g u.val) :
    HasDerivAt (fun r => physicalDerivative B u i j g (κ B u i * r))
      (hessM B u i j g) 0 := by
  have ht := ((hasDerivAt_id' (0:ℝ)).const_mul (κ B u i))
  have he := HasDerivAt.fun_sum (u:=Finset.univ) fun a _ =>
    (path_op B u i j a h hs).mul (angular_derivative B u i g a hc hr)
  have he' := he
  rw [← show κ B u i * (0:ℝ) = 0 by simp] at he'
  apply (he'.comp 0 ht).congr_deriv
  simp only [mul_zero,mul_one,path_initial,inverse_initial (hs u),diag,Pi.inv_apply,ite_mul,
    zero_mul,angularDerivative,curve_zero,vector_zero,Finset.sum_add_distrib,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true]
  rw [hessM,add_mul,add_comm]
  congr 1
  · unfold κ
    ring
  · rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by
      rw [(H_codazzi B u h hs).swap a i j,(H_codazzi B u h hs).symm i a j,H₁]
      ring

end UnifiedFlow.Material
