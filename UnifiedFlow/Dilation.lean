module

public import UnifiedFlow.Data

@[expose] public section
noncomputable section
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

open RadiiFlow
namespace UnifiedFlow
open RadiiFlow.Motion RadiiFlow.Orbit
variable {n : ℕ} {p c : ℝ} {D : Set ℝ} {g h : Profile n}
    {X : ℝ → Surface n} {L : Surface n}
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 150000

/-- The factor in the proof of Corollary 4, with V(K) = V(B). -/
def lambda (p : ℝ) (g h : Profile n) : ℝ :=
  let I := Entropy.moment (dω n) g p h
  let A := ((n:ℝ)+1) * ball n
  if p = (n:ℝ)+1 then (A / (V h * I)) ^ (((n:ℝ)+1)⁻¹)
    else (I / A) ^ (((n:ℝ)+1-p)⁻¹)

theorem soliton_integral (hg : ∀ u, 0 < g u)
    (hy : ∃ y : Spherical.Space n, ⇑(Spherical.Space.S n y) = h)
    (he : Soliton n p g h c) :
    c * Entropy.moment (dω n) g p h = ((n:ℝ)+1) * V h := by
  obtain ⟨hp,_,σ,hs,hr⟩ := he
  rw [integral_volume hy hp hs]
  exact (Entropy.mixed_of_rate hg hp hr).symm

theorem lambda_eq (hg : ∀ u, 0 < g u)
    (hy : ∃ y : Spherical.Space n, ⇑(Spherical.Space.S n y) = h)
    (he : Soliton n p g h c) (hv : V h = ball n) :
    0 < lambda p g h ∧ lambda p g h ^ (1+(n:ℝ)-p) * c =
      if p = (n:ℝ)+1 then V (fun u => lambda p g h * h u) else 1 := by
  have hi := soliton_integral hg hy he
  rw [hv] at hi
  have hc := he.2.1
  have hb := ball_pos n
  have hv' : 0 < V h := hv.symm ▸ hb
  have hm : 0 < Entropy.moment (dω n) g p h :=
    pos_of_mul_pos_right (hi.symm ▸ (mul_pos (by positivity : 0 < (n:ℝ)+1) hb)) hc.le
  have ha : 0 < lambda p g h := by
    unfold lambda
    dsimp only
    split <;> positivity
  refine ⟨ha,?_⟩
  split_ifs with hp
  · have hl : lambda p g h ^ (n+1) = c / V h := by
      unfold lambda
      dsimp only
      rw [ite_eq_left hp,← Real.rpow_natCast,Nat.cast_add,Nat.cast_one,Real.rpow_inv_rpow
        (by positivity) (by positivity),← hi]
      field_simp
    obtain ⟨x,rfl⟩ := hy
    obtain ⟨hh,_,_,hs,_⟩ := he
    rw [show 1+(n:ℝ)-p = 0 by linarith,Real.rpow_zero,one_mul,V_scale hh hs ha,hl,
      div_mul_cancel₀ _ hv'.ne']
  · unfold lambda
    dsimp only
    rw [ite_eq_right hp,add_comm 1 (n:ℝ),Real.rpow_inv_rpow (by positivity)
      (sub_ne_zero.mpr (Ne.symm hp)),← hi]
    field_simp

/-- Equations (1-4) and (1-5), in the parametrization by the outer normal. -/
def Minkowski (p : ℝ) (g : Profile n) (L : Surface n) : Prop :=
  InitialHypersurface L ∧ Embedding.Outward L id ∧ Symmetric (Embedding.support L) ∧
  Soliton n p g (Embedding.support L)
    (if p = (n:ℝ)+1 then V (Embedding.support L) else 1)

theorem dilate_limit (hg : ∀ u, 0 < g u) (H : Limit p g D X L c)
    (he : Symmetric (Embedding.support L)) :
    ∃ B, Minkowski p g B ∧ ∀ u,
      Embedding.support B u = lambda p g (Embedding.support L) * Embedding.support L u := by
  obtain ⟨x,hx⟩ := surface_support H.smooth H.equation.1
  obtain ⟨ha,hr⟩ := lambda_eq hg ⟨x,hx⟩ H.equation H.volume
  let a := lambda p g (Embedding.support L)
  have hs : Newton.Smooth (extend (a • Embedding.support L)) := by
    rw [← ContinuousMap.coe_injective hx,← map_smul]
    exact Spherical.Space.smooth _
  have hf := scale_soliton H.equation ha
  rw [hr] at hf
  obtain ⟨B,hB,ho,hb,_⟩ := realized hs hf
  refine ⟨B,⟨hB,ho,?_,?_⟩,fun u => ?_⟩
  · rw [hb]
    exact fun u => congrArg (a * ·) (he u)
  · rw [hb]
    exact hf
  · rw [hb]; rfl

end UnifiedFlow
