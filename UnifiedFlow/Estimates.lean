module

public import UnifiedFlow.Section4
public import UnifiedFlow.Restart
public import UnifiedFlow.Curvature
public import RadiiFlow.EstimatesStandaloneFlow

@[expose] public section
noncomputable section
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

open RadiiFlow
namespace UnifiedFlow
open Parabolic
variable {n : ℕ} {p a b : ℝ} {D : Set ℝ} {φ : Ambient n → ℝ} {z : ℝ → Spherical.Space n}
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000

/-- Lemma 8 in the auxiliary normalization. -/
theorem radii_bounds (hn : 0 < n) (hs : Newton.Smooth φ) (hp : ∀ u : Sphere n, 0 < φ u.val)
    (hc : Convex ℝ D) (h₀ : 0 ∈ D) (hi : ∀ t ∈ D, 0 < t → t ∈ interior D)
    (F : Trajectory n p φ D z)
    (ha : 0 < a) (hh : ∀ t ∈ D, ∀ u, supp z t u ∈ Icc a b)
    {A d : ℝ} (hA : 0 < A) (hσ : ∀ t ∈ D, ∀ u, dens n z t u ∈ Icc A d) :
    UniformBounds D z := by
  obtain ⟨f,hf⟩ := datum_lift hs
  have hm : NormalizedOn n p (Spherical.Space.S n f) D (supp z) (dens n z) := by
    rw [hf]
    exact F.eqn
  obtain ⟨m,M,h₁,h₂,h'⟩ := classical_uniform_curvatures (d:=d) hn f
    (by rw [hf]; exact hp) hc h₀ hi F.cont (F.diff hs) hm ha hA
    (fun s hst _ u => ⟨hh s hst u,hσ s hst u⟩)
  exact bounds_of_inverse ha h₁ h₂ hh (fun t ht => h' t ht (F.times ht))

/-- The upper Gauss curvature estimate quoted in §4.2 is supplied
by the speed estimate in the principal-radii flow. The lower estimate
uses the polar flow and the half-interval argument on pp. 271–272. -/
theorem global_bounds (hn : 0 < n) (hφ : Newton.Smooth φ) (hφ₀ : ∀ u : Sphere n, 0 < φ u.val)
    {s : Ambient n → ℝ} (hs : Newton.Smooth s) (hpos : ∀ u : Sphere n, 0 < s u.val)
    (F : Started hn p φ z) (ha : 0 < a) (hh : ∀ t, 0 ≤ t → ∀ u, supp z t u ∈ Icc a b) :
    UniformBounds (Ici 0) z := by
  obtain ⟨d,_,hhi⟩ := F.density_upper hφ hs hpos ha hh
  have G := Trajectory.global F.flow
  obtain ⟨A,hA,hlo⟩ := Estimates.lemma_2_9_full hn le_rfl hφ hφ₀ (convex_Ici _) le_rfl
    (fun t _ ht => by rwa [interior_Ici]) G.cont (G.diff hφ) G.eqn ha (fun t ht _ => hh t ht)
  exact radii_bounds hn hφ hφ₀ (convex_Ici _) le_rfl
    (fun t _ ht => by rwa [interior_Ici]) G ha hh (d:=d) hA
    (fun t ht u => ⟨hlo t ht ht u,hhi t ht u⟩)

end UnifiedFlow
