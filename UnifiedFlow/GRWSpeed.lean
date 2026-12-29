module

public import UnifiedFlow.GRWContact

/-! # Writing the inverse matrix evolution in principal coordinates -/

@[expose] public section
noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open RadiiFlow RadiiFlow.Estimates RadiiFlow.Estimates.Least RadiiFlow.Gauss
open RadiiFlow.EvolutionTensor Spherical.Newton Homotopy Parabolic

namespace UnifiedFlow.GRW

variable {n : ℕ} (B : Body n) (u : Directions n) (i j a b : Fin n)


open GuanMa GuanMa.Parallel Pinching

theorem linear_eq (h : Hom B.s) (hs : B.Strict) (v : Fin n → ℝ) :
    linear B u n v = σ B u n u.val * linearRatio n (B.radii u) v := by
  have hp := pk_pos (le_refl n) (hs u)
  rw [σ_initial B u n h,EvolutionTensor.linear,linearRatio,sigma]
  simp [mul_div_cancel₀ _ hp.ne']

theorem quadratic_eq (h : Hom B.s) (hs : B.Strict) :
    EvolutionTensor.quadratic B u n i i =
      σ B u n u.val * (grad B u i ^ 2 - sq B u i) := by
  have hp := pk_pos (le_refl n) (hs u)
  have he : grad B u i ^ 2 - sq B u i = densitySecond n (B.radii u) (M B u i) :=
    (top_second (hs u) (fun a b => EvolutionTensor.symmetric B u i a b h)).symm
  rw [he,densitySecond,density_hessian,σ_initial B u n h,EvolutionTensor.quadratic,sigma]
  simp [dd,M,mul_div_cancel₀ _ hp.ne']

theorem extra_eq (h : Hom B.s) (hs : B.Strict) :
    extra B u n i i = σ B u n u.val * sq B u i := by
  rw [extra,linear_eq B u h hs,top_first (hs u)]
  simp only [pair,sq,M,_root_.sq]

theorem d_sigma (h : Hom B.s) (hs : B.Strict) :
    d (σ B u n) u.val (direction B u i) = σ B u n u.val * grad B u i := by
  have he : σ B u n = matrixPk n ∘ shape B u := by
    funext y
    simp [EvolutionTensor.σ]
  rw [he,d,fderiv_comp _ ((matrixPk_smooth n).differentiable (by simp) _)
    ((shape_c B u).differentiableAt (by simp)),ContinuousLinearMap.comp_apply,
    Function.comp_apply,shape_initial B u h,density_differential,matrixPk_diag]
  simp [grad,densityFirst,M,d,mul_div_cancel₀ _ (pk_pos (le_refl n) (hs u)).ne']

variable (p : ℝ) (f : Spherical.Space n)

def first := deriv (thetaLine u B i p f) 0 / thetaLine u B i p f 0
def second := twice (thetaLine u B i p f) / thetaLine u B i p f 0
def speedAt := Θ B p f u.val * σ B u n u.val
def trace := ∑ a, κ B u a
def lapInv := ∑ a, κ B u a * V₂ B u a i i

theorem theta_sphere (s : ℝ) :
    Θ B p f (curve B u i s) = thetaLine u B i p f s := by
  have hu : Continuation.unit (curve B u i s) = (point B u i s).val := by
    simp [curve,Continuation.unit]
  rw [Θ,hu,Spatial.extSupport,extend_dir]
  rfl

theorem theta_zero : thetaLine u B i p f 0 = Θ B p f u.val := by
  rw [← theta_sphere,curve_zero]

theorem theta_pos (hφ : ∀ v, 0 < Spherical.Space.S n f v) : 0 < Θ B p f u.val := by
  have hu : Continuation.unit u.val = u.val := by simp [Continuation.unit]
  rw [Θ,hu,Spatial.extSupport,extend_dir]
  exact mul_pos (hφ u) (Real.rpow_pos_of_pos (B.positive u) _)

theorem speed_pos (h : Hom B.s) (hs : B.Strict) (hφ : ∀ v, 0 < Spherical.Space.S n f v) :
    0 < speedAt B u p f := by
  rw [speedAt,σ_initial B u n h]
  exact mul_pos (theta_pos B u p f hφ) (sigma_pos le_rfl (hs u))

theorem theta_first (hφ : ∀ v, 0 < Spherical.Space.S n f v) :
    d (Θ B p f) u.val (direction B u i) = Θ B p f u.val * first B u i p f := by
  have hd : HasDerivAt (curve B u i) (direction B u i) 0 := point_deriv B u i
  have he : ContDiffAt ℝ ∞ (Θ B p f) (curve B u i 0) := by rw [curve_zero]; exact Θ_c _ _ _ _
  have hh : Θ B p f ∘ curve B u i = thetaLine u B i p f := funext (theta_sphere B u i p f)
  rw [first,theta_zero,mul_div_cancel₀ _ (theta_pos B u p f hφ).ne',
    ← hh,((he.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hd).deriv,curve_zero]
  rfl

theorem theta_second (hφ : ∀ v, 0 < Spherical.Space.S n f v) :
    dd (Θ B p f) u.val (direction B u i) (direction B u i) = Θ B p f u.val * second B u i p f := by
  have hr (s : ℝ) (hp : 0 < s) : Θ B p f (s • u.val) = Θ B p f u.val := by
    simp [Θ,Continuation.unit,norm_smul,abs_of_pos hp,smul_smul,hp.ne']
  rw [second,theta_zero,mul_div_cancel₀ _ (theta_pos B u p f hφ).ne',
    ← along_circle B u i (Θ_c B u p f) hr,show
      (fun t => Θ B p f (curve B u i t)) = thetaLine u B i p f from funext (theta_sphere _ _ _ _ _)]

def reactionTerm :=
  -(n+1:ℝ) * κ B u i ^ 2 + trace B u * κ B u i -
    κ B u i ^ 2 * (sq B u i + grad B u i ^ 2 +
      2 * first B u i p f * grad B u i + second B u i p f)

theorem inv_reaction (h : Hom B.s) (hs : B.Strict) (hφ : ∀ v, 0 < Spherical.Space.S n f v) (E : ℝ) :
    L B u n p f i i (op B u) + inverseReaction B u n p f i i E =
      speedAt B u p f * (lapInv B u i + reactionTerm B u i p f) + E * κ B u i := by
  have hl : lap B u n i i (op B u) = σ B u n u.val * lapInv B u i := by
    rw [lap,linear_eq B u h hs,top_first (hs u)]
    simp [lapInv,κ,V₂,div_eq_mul_inv,mul_comm]
  have ht : linear B u n 1 = σ B u n u.val * trace B u := by
    rw [linear_eq B u h hs,top_first (hs u)]
    simp [trace,κ]
  have hi : invR B u i i = κ B u i := by
    rw [invR,inverse_initial (hs u)]
    simp [diag,κ]
  rw [L,hl,inverseReaction,contraction_eq B u i i hs,hi,ht,extra_eq B u i h hs,
    quadratic_eq B u i h hs,skew_zero,terms,theta_first B u i p f hφ,d_sigma B u i h hs,
    theta_second B u i p f hφ,speedAt,reactionTerm]
  simp only [δ,ite_true,κ]
  ring

end UnifiedFlow.GRW
