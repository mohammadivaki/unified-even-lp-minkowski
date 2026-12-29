module

public import UnifiedFlow.Main

@[expose] public section
noncomputable section
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

open RadiiFlow
namespace UnifiedFlow
open RadiiFlow.Motion
variable {n : ℕ} {p c : ℝ} {D : Set ℝ} {g h : Profile n}
    {X : ℝ → Surface n} {ν : ℝ → Sphere n → Sphere n} {Z : Surface n}
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000

theorem determinant (r : Fin n → ℝ) : sigma n r = ∏ i, r i := by
  rw [sigma,pk_top,Nat.choose_self,Nat.cast_one,div_one]

/-- Equation (1-1) for the initial material labels. -/
theorem Solution.equation_1_1 (F : Solution p g Z D X ν) (t) (ht : t ∈ D) (y) :
    ∃ κ : Fin n → ℝ, (∀ i, 0 < κ i) ∧
      PrincipalRadii (Motion.support X t) (ν t y) (fun i => (κ i)⁻¹) ∧
      HasDerivWithinAt (fun r => X r y)
        ((g (ν t y) * ⟪X t y,(ν t y).val⟫ ^ (2-p) / ∏ i, κ i) • (ν t y).val) D t := by
  obtain ⟨κ,hp,hr,hd⟩ := F.maximal.flow.equation t ht y
  have he : sigma (n-n) κ = 1 := by
    rw [Nat.sub_self,sigma,pk_zero,Nat.choose_zero_right,Nat.cast_one,div_one]
  rw [he,determinant,← mul_div_assoc,mul_one] at hd
  exact ⟨κ,hp,hr,hd⟩

/-- Equation (1-2) in the Gauss parametrization. -/
theorem Solution.equation_1_2 (F : Solution p g Z D X ν) (t) (ht : t ∈ D) (u) :
    ∃ r : Fin n → ℝ, PrincipalRadii (Motion.support X t) u r ∧
      HasDerivWithinAt (fun s => Motion.support X s u)
        (g u * (Motion.support X t u) ^ (2-p) * ∏ i, r i) D t := by
  obtain ⟨S,hf,_⟩ := F.maximal.flow.support_flow F.maximal.domain.window le_rfl
  obtain ⟨hs,he⟩ := hf t ht
  obtain ⟨r,hr,he'⟩ := hs u
  rw [determinant] at he'
  refine ⟨r,hr,?_⟩
  rw [he']
  exact (he u).2

/-- Equation (1-3), with the determinant written in a principal frame. -/
theorem equation_1_3 (hg : ∀ u, 0 < g u) (hs : Soliton n p g h c) (u) :
    ∃ r : Fin n → ℝ, PrincipalRadii h u r ∧
      h u ^ (1-p) * ∏ i, r i = c / g u := by
  obtain ⟨_,_,S,hσ,he⟩ := hs
  obtain ⟨r,hr,hr'⟩ := hσ u
  refine ⟨r,hr,?_⟩
  rw [← determinant,hr',eq_div_iff (hg u).ne']
  have hu := he u
  unfold RadiiFlow.rate at hu
  rw [← hu]
  ring

theorem equation_1_4 (hp : p ≠ (n:ℝ)+1) (hg : ∀ u, 0 < g u)
    (hs : Minkowski p g Z) (u) :
    ∃ r : Fin n → ℝ, PrincipalRadii (Embedding.support Z) u r ∧
      Embedding.support Z u ^ (1-p) * ∏ i, r i = 1 / g u := by
  have he := hs.2.2.2
  rw [ite_eq_right hp] at he
  exact equation_1_3 hg he u

theorem equation_1_5 (hg : ∀ u, 0 < g u) (hs : Minkowski ((n:ℝ)+1) g Z) (u) :
    ∃ r : Fin n → ℝ, PrincipalRadii (Embedding.support Z) u r ∧
      (∏ i, r i) / Embedding.support Z u ^ n = V (Embedding.support Z) / g u := by
  have he := hs.2.2.2
  rw [ite_eq_left rfl] at he
  obtain ⟨r,hr,h⟩ := equation_1_3 hg he u
  rw [show 1-((n:ℝ)+1) = -(n:ℝ) by ring,Real.rpow_neg (he.1 u).le,
    Real.rpow_natCast,inv_mul_eq_div] at h
  exact ⟨r,hr,h⟩

end UnifiedFlow
