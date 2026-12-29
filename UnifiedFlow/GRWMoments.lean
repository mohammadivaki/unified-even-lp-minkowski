module

public import UnifiedFlow.GRWTerms
public import RadiiFlow.EvolutionTensor

/-! # The diagonal first and second variations in (A-1) -/

@[expose] public section
noncomputable section

open Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open RadiiFlow RadiiFlow.Estimates RadiiFlow.Estimates.Least RadiiFlow.Gauss
open RadiiFlow.EvolutionTensor Spherical.Newton Homotopy Parabolic

namespace UnifiedFlow.GRW


open Pinching
open Finset hiding diag

variable {n : ℕ} (r v : Fin n → ℝ) (s : Finset (Fin n)) (k : ℕ)


def X := ∑ a ∈ s, v a / r a
def T := ∑ a ∈ s, (v a / r a)^2
def monomial (t : ℝ) := ∏ a ∈ s, (r a + t * v a)

theorem monomial_zero : monomial r v s 0 = ∏ a ∈ s, r a := by
  simp [monomial]

theorem monomial_jet (hr : ∀ a, 0 < r a) :
    CircleJet (monomial r v s) 0 (X r v s) (X r v s ^ 2 - T r v s) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [show monomial r v ∅ = fun _ => 1 by ext; simp [monomial]]
    simp [X,T]
    refine ⟨Eventually.of_forall (fun _ => differentiableAt_const _),?_,?_⟩
    · simpa using hasDerivAt_const (0:ℝ) (1:ℝ)
    · simpa using hasDerivAt_const (0:ℝ) (0:ℝ)
  | @insert a s ha ih =>
    let f := fun t : ℝ => r a + t * v a
    have hd (t) : HasDerivAt f (v a) t := by
      simpa only [one_mul,f] using ((hasDerivAt_id' t).mul_const (v a)).const_add (r a)
    have h₁ : CircleJet f 0 (v a / r a) 0 := by
      have he : deriv f = fun _ => v a := funext (fun t => (hd t).deriv)
      refine ⟨Eventually.of_forall (fun t => (hd t).differentiableAt),?_,?_⟩
      · rw [show f 0 = r a by simp [f],mul_div_cancel₀ _ (hr a).ne']
        exact hd 0
      · rw [he,mul_zero]
        exact hasDerivAt_const _ _
    have he : monomial r v (insert a s) = f * monomial r v s := by
      ext
      simp [monomial,prod_insert ha,f]
    have hg := h₁.mul ih
    rw [he]
    simp only [X,T,sum_insert ha] at hg ⊢
    convert hg using 1
    ring

theorem density_monomials :
    densityLine k r (diag v) =
      fun t => ∑ s ∈ univ.powersetCard k, monomial r v s t := by
  funext t
  have he : diag r + t • diag v = diag (r + t • v) := by
    funext a b
    by_cases h : a = b <;> simp [diag,h]
  rw [densityLine,he,matrixPk_diag]
  rfl

theorem monomial_diff (t : ℝ) : DifferentiableAt ℝ (monomial r v s) t := by
  unfold monomial
  fun_prop

theorem density_moments (hk : k ≤ n) (hr : ∀ i, 0 < r i) :
    pk k r * densityFirst k r (diag v) =
      ∑ s ∈ univ.powersetCard k, (∏ i ∈ s, r i) * X r v s ∧
    pk k r * densitySecond k r (diag v) =
      ∑ s ∈ univ.powersetCard k, (∏ i ∈ s, r i) * (X r v s^2 - T r v s) := by
  have hj := densityLine_jet (pk_pos hk hr) (diag v)
  have he : deriv (densityLine k r (diag v)) =
      fun t => ∑ s ∈ univ.powersetCard k, deriv (monomial r v s) t := by
    funext t
    rw [density_monomials]
    exact (HasDerivAt.fun_sum (u:=univ.powersetCard k)
      (fun s _ => (monomial_diff r v s t).hasDerivAt)).deriv
  constructor
  · have hh := hj.first
    rw [densityLine_zero,density_monomials] at hh
    simpa only [monomial_zero] using hh.unique (HasDerivAt.fun_sum (u:=univ.powersetCard k)
      fun s _ => (monomial_jet r v s hr).first)
  · have hh := hj.second
    rw [densityLine_zero,he] at hh
    simpa only [monomial_zero] using hh.unique (HasDerivAt.fun_sum (u:=univ.powersetCard k)
      fun s _ => (monomial_jet r v s hr).second)

end UnifiedFlow.GRW
