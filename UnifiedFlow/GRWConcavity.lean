module

public import UnifiedFlow.GRWMoments

/-! # The concavity estimate preceding (A-1) -/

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


theorem complement_bound (hs : s.card = k) :
    (S r v - X r v s)^2 ≤ ((n:ℝ)-k) * (U r v - T r v s) := by
  have he : S r v - X r v s = X r v sᶜ := by
    rw [S,X,X,← s.sum_add_sum_compl,add_sub_cancel_left]
  have hu : U r v - T r v s = T r v sᶜ := by
    rw [U,T,T,← s.sum_add_sum_compl,add_sub_cancel_left]
  have hm : k ≤ n := by simpa [hs] using Finset.card_le_univ s
  have hc : (sᶜ.card:ℝ) = (n:ℝ) - k := by
    rw [Finset.card_compl,hs,Fintype.card_fin,Nat.cast_sub hm]
  rw [he,hu,← hc]
  simpa [X,T] using Finset.sum_mul_sq_le_sq_mul_sq sᶜ
    (fun _ => (1:ℝ)) (fun a => v a / r a)

theorem subset_bound (hs : s.card = k) (hm : k < n) (z : ℝ) :
    let m := (n:ℝ)-k
    (m+1)*z^2 - 2*S r v*z + S r v^2 - m*U r v ≤
      m*(X r v s^2 - T r v s) + 2*((m+1)*z - S r v)*(z-X r v s) := by
  dsimp only
  have hg : (0:ℝ) < (n:ℝ) - k := sub_pos.mpr (by exact_mod_cast hm)
  linear_combination complement_bound r v s k hs +
    mul_nonneg (show 0 ≤ (n:ℝ)-k+1 by linarith) (sq_nonneg (z-X r v s))

/-- The diagonal second derivative test for concavity of the
quotient (σₙ/σₖ)^(1/(n−k)), proved by summing over k-subsets. -/
theorem quotient_concavity (hk : k < n) (hr : ∀ i, 0 < r i) :
    let m := (n:ℝ)-k
    let z := densityFirst k r (diag v)
    (m+1)*z^2 - 2*S r v*z + S r v^2 - m*U r v ≤
      m*densitySecond k r (diag v) := by
  let m := (n:ℝ)-k
  let z := densityFirst k r (diag v)
  let L := (m+1)*z^2 - 2*S r v*z + S r v^2 - m*U r v
  let c := 2*((m+1)*z - S r v)
  let P (s : Finset (Fin n)) := ∏ i ∈ s, r i
  have he : pk k r * L ≤
      ∑ s ∈ univ.powersetCard k, (m * (P s * (X r v s^2 - T r v s)) +
        c * (P s * z - P s * X r v s)) := by
    change (∑ s ∈ univ.powersetCard k, P s) * L ≤ _
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun s hs => ?_
    have hp : 0 < P s := Finset.prod_pos fun i _ => hr _
    have hb : L ≤ m * (X r v s^2 - T r v s) + c * (z-X r v s) :=
      subset_bound r v s k (mem_powersetCard.mp hs).2 hk z
    exact (mul_le_mul_of_nonneg_left hb hp.le).trans_eq (by ring)
  obtain ⟨h₁,h₂⟩ := density_moments r v k hk.le hr
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    Finset.sum_sub_distrib,← Finset.sum_mul,← h₁,← h₂] at he
  change pk k r * L ≤ m * (pk k r * densitySecond k r (diag v)) +
    c * (pk k r * z - pk k r * z) at he
  rw [sub_self,mul_zero,add_zero,mul_left_comm m] at he
  exact le_of_mul_le_mul_left he (pk_pos hk.le hr)

end UnifiedFlow.GRW
