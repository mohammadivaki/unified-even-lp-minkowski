module

public import UnifiedFlow.ImageHigher

@[expose] public section
noncomputable section
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

open RadiiFlow
namespace UnifiedFlow
open RadiiFlow.Motion Parabolic
variable {n : ℕ} {p : ℝ} {D : Set ℝ} {φ s : Ambient n → ℝ} {Z : Surface n}
    {X : ℝ → Surface n} {ν : ℝ → Sphere n → Sphere n}
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 200000

variable {g : Profile n}

/-- Theorem 1. The support function of the evolving body is even. For
p ≥ 1 the whole volume-normalized flow converges to the same limit. -/
theorem theorem_1 (hn : 2 ≤ n) (hp : -(n:ℝ)-1 < p)
    (hg : ChristoffelMinkowski.Paper.Smooth g) (hφ₀ : ∀ u, 0 < g u)
    (he : Symmetric g)
    (hZ : InitialHypersurface Z) (h₀ : ∀ u, 0 < Embedding.support Z u)
    (hs : Symmetric (Embedding.support Z)) :
    ∃ D X ν L c, Solution p g Z D X ν ∧
      (∀ t ∈ D, Symmetric (Motion.support X t)) ∧
      Limit p g D X L c ∧ GeometricSubsequence p g D X L c ∧
      Symmetric (Embedding.support L) ∧
      (1 ≤ p → FullLimit D X (Embedding.support L)) := by
  rcases lt_or_ge ((n:ℝ)+1) p with hsup|_
  · obtain ⟨D,X,ν,L,c,G,hX,_,hL,hf,H,hG⟩ := Image.theorem_1_smooth hn hsup hg hφ₀ he hZ h₀ hs
    exact ⟨D,X,ν,L,c,G,hX,H,hG,hL,fun _ => hf⟩
  obtain ⟨φ,hφ,rfl⟩ := extend_weight hg
  have hn' : 0 < n := by omega
  obtain ⟨D,X,ν,s,z,a,r,h,F⟩ := existence hn' hp hφ hφ₀ hZ h₀ (Or.inl ⟨hs,he⟩)
  have hy : ∀ t, 0 ≤ t → Symmetric (supp z t) :=
    parity hn' le_rfl hφ hφ₀ (convex_Ici _) le_rfl (Trajectory.global F.solution.flow)
      he (by rwa [h]) F.solution.initial
  obtain ⟨L,c,hL,hE,hf,hG⟩ := F.section_4_1
  exact ⟨D,X,ν,L,c,F.result hφ,F.symmetric hy,hL,hG,hE hy,fun h₁ =>
    hf (one_even F.solution.evolution F.solution.estimates.some h₁ hy)⟩

/-- Theorem 2. No symmetry of the speed or the initial body is required. -/
theorem theorem_2 (hn : 2 ≤ n) (hp : -(n:ℝ)-1 < p) (hp' : p ≤ -(n:ℝ))
    (hg : ChristoffelMinkowski.Paper.Smooth g) (hφ₀ : ∀ u, 0 < g u)
    (hZ : InitialHypersurface Z) (h₀ : ∀ u, 0 < Embedding.support Z u)
    (hm : (∫ u : Sphere n, (1 / (g u * Embedding.support Z u ^ (1-p))) • u.val ∂dω n) = 0) :
    ∃ D X ν L c, Solution p g Z D X ν ∧
      Limit p g D X L c ∧ GeometricSubsequence p g D X L c := by
  obtain ⟨φ,hφ,rfl⟩ := extend_weight hg
  have hc := (centered_iff hφ.cont hφ₀ (Embedding.support Z).continuous h₀ (p := p)).mpr hm
  obtain ⟨D,X,ν,s,z,a,r,_,F⟩ := existence (by omega) hp hφ hφ₀ hZ h₀
    (Or.inr ⟨hc,Or.inl hp'⟩)
  obtain ⟨L,c,hL,_,_,hG⟩ := F.section_4_1
  exact ⟨D,X,ν,L,c,F.result hφ,hL,hG⟩

/-- Theorem 3. The volume normalization fixes the radius of the limiting sphere. -/
theorem theorem_3 (hn : 2 ≤ n) (hp : -(n:ℝ)-1 < p) (hp' : p ≠ 1)
    (hZ : InitialHypersurface Z) (h₀ : ∀ u, 0 < Embedding.support Z u)
    (hm : (∫ u : Sphere n, (1 / Embedding.support Z u ^ (1-p)) • u.val ∂dω n) = 0) :
    ∃ D X ν, Solution p (fun _ => 1) Z D X ν ∧ FullLimit D X 1 := by
  rcases lt_or_ge ((n:ℝ)+1) p with hsup|_
  · obtain ⟨D,X,ν,_,_,G,_,_,h⟩ := Image.theorem_3_smooth hn hsup hZ h₀ hm
    exact ⟨D,X,ν,G,h⟩
  have hφ : Newton.Smooth (fun _ : Ambient n => (1:ℝ)) := fun _ => contDiffAt_const
  have hc : Centered p (fun _ => 1) (Embedding.support Z) :=
    (centered_iff continuous_const (fun _ => one_pos) (Embedding.support Z).continuous h₀).mpr
      (by simpa only [one_mul] using hm)
  obtain ⟨D,X,ν,s,z,a,r,_,F⟩ := existence (by omega) hp hφ (fun _ => one_pos) hZ h₀
    (Or.inr ⟨hc,Or.inr ⟨fun _ => rfl,hp'⟩⟩)
  exact ⟨D,X,ν,F.result hφ,round hn hp hp' F⟩

/-- Corollary 4. Start from the unit sphere, choose the subsequential
limit in Theorem 1 and dilate it by the factor on p. 262. -/
theorem corollary_4 (hn : 2 ≤ n) (hp : -(n:ℝ)-1 < p)
    (hφ : ChristoffelMinkowski.Paper.Smooth g) (hφ₀ : ∀ u, 0 < g u)
    (he : Symmetric g) :
    ∃ B, Minkowski p g B := by
  obtain ⟨Z,hZ,_,hz⟩ := sphere_surface n
  obtain ⟨D,X,ν,L,c,_,_,hL,_,hs,_⟩ := theorem_1 hn hp hφ hφ₀ he hZ
    (by rw [hz]; exact fun _ => one_pos) (by rw [hz]; exact fun _ => rfl)
  obtain ⟨B,hB,_⟩ := dilate_limit hφ₀ hL hs
  exact ⟨B,hB⟩

end UnifiedFlow
