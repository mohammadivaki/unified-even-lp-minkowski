module

public import UnifiedFlow.ImageFirstOrder

/-! # The weighted planar cases of Ivaki (2016), §8.1

The curvature image argument gives subsequential convergence in the
C¹ topology. In the even case with p > 1, Image.theorem_1_c1 yields
convergence of the whole family.
-/

@[expose] public section
noncomputable section
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
open RadiiFlow RadiiFlow.Motion

namespace UnifiedFlow.Image
variable {p : ℝ} {Z : Surface 1} {g : Profile 1}

set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 200000

/-- The subsequence in the proof of Theorem A2. -/
theorem theorem_A2_subsequence (hp : -2 < p) (hp1 : p ≠ 1)
    (hg : ChristoffelMinkowski.Paper.Smooth g) (hφ₀ : ∀ u, 0 < g u)
    (he : Symmetric g) (hZ : InitialHypersurface Z) (h₀ : ∀ u, 0 < Embedding.support Z u)
    (hs : Symmetric (Embedding.support Z)) :
    ∃ D X ν t L c, Solution p g Z D X ν ∧
      (∀ s ∈ D, Symmetric (Motion.support X s)) ∧
      C1Subsequence p g D X t L c ∧ Symmetric (Embedding.support L) := by
  obtain ⟨φ,hφ,rfl⟩ := extend_weight hg
  have hp₂ : -(↑(1:ℕ) : ℝ)-1 < p := by norm_num; linarith
  obtain ⟨D,X,ν,t,L,c,G,hL,h⟩ := section_8_1_c1 one_pos hp₂ hp1 hφ hφ₀ hZ h₀
    (Or.inl ⟨hs,he⟩)
  exact ⟨D,X,ν,t,L,c,G,(h hs he).1,hL,(h hs he).2⟩

/-- The subsequence in the proof of Theorem A3. -/
theorem theorem_A3_subsequence (hp : -2 < p) (hp' : p ≤ -1)
    (hg : ChristoffelMinkowski.Paper.Smooth g) (hφ₀ : ∀ u, 0 < g u)
    (hZ : InitialHypersurface Z) (h₀ : ∀ u, 0 < Embedding.support Z u)
    (hm : (∫ u : Sphere 1, (1 / (g u * Embedding.support Z u ^ (1-p))) • u.val ∂dω 1) = 0) :
    ∃ D X ν t L c, Solution p g Z D X ν ∧ C1Subsequence p g D X t L c := by
  obtain ⟨φ,hφ,rfl⟩ := extend_weight hg
  have hc := (centered_iff hφ.cont hφ₀ (Embedding.support Z).continuous h₀ (p := p)).mpr hm
  have hp₂ : -(↑(1:ℕ) : ℝ)-1 < p := by norm_num; linarith
  obtain ⟨D,X,ν,t,L,c,G,hL,_⟩ := section_8_1_c1 one_pos hp₂ (by linarith) hφ hφ₀ hZ h₀
    (Or.inr ⟨hc,Or.inl (by simpa only [Nat.cast_one] using hp')⟩)
  exact ⟨D,X,ν,t,L,c,G,hL⟩

end UnifiedFlow.Image
