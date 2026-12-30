module

public import UnifiedFlow.ImageFirstOrder
public import UnifiedFlow.Higher

/-! # Smooth convergence following the curvature image proof of §4.1

We apply the same regularity argument to the C¹ limit found in §8.1
of Ivaki (2016). The smooth convergence for p > n+1 is additional.
-/

@[expose] public section
noncomputable section
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

open RadiiFlow
namespace UnifiedFlow.Image
open RadiiFlow.Motion Parabolic
variable {n : ℕ} {p : ℝ} {D : Set ℝ} {φ s : Ambient n → ℝ} {Z : Surface n}
    {X : ℝ → Surface n} {ν : ℝ → Sphere n → Sphere n}
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 200000

variable {g : Profile n}

/-- The selected sequence in §4.1 converges smoothly to the same limit.
The stationary equation and the constant both come from the curvature
image argument, before the estimates of §4.2. -/
theorem section_4_2_subsequence (hn : 0 < n) (hp : -(n:ℝ)-1 < p) (hp1 : p ≠ 1)
    (hg : ChristoffelMinkowski.Paper.Smooth g) (hφ₀ : ∀ u, 0 < g u)
    (hZ : InitialHypersurface Z) (h₀ : ∀ u, 0 < Embedding.support Z u)
    (had : Admissible p g (Embedding.support Z)) :
    ∃ D X ν t L c, Solution p g Z D X ν ∧ C1Subsequence p g D X t L c ∧
      UnifiedFlow.SmoothLimit atTop
        (fun i => Embedding.support (rescale (X (t i).val))) (Embedding.support L) ∧
      Limit p g D X L c ∧ GeometricSubsequence p g D X L c ∧
      (Symmetric (Embedding.support Z) → Symmetric g →
        (∀ t ∈ D, Symmetric (Motion.support X t)) ∧ Symmetric (Embedding.support L)) := by
  obtain ⟨φ,hφ,rfl⟩ := extend_weight hg
  obtain ⟨D,X,ν,t,L,c,G,H,hs⟩ := section_8_1_c1 hn hp hp1 hφ hφ₀ hZ h₀ had
  obtain ⟨ψ,s,z,a,r,_,F⟩ := G.estimates hn hp hg hφ₀ hZ h₀ had
  have h := F.upgrade_along (q:=t) (L:=L) (w:=id) tendsto_id H.converges
  obtain ⟨B,K,hB,hK,hbk⟩ := H.bodies
  exact ⟨D,X,ν,t,L,c,G,H,h,⟨H.smooth,H.normal,H.volume,H.equation,t,H.strict,H.time,h⟩,
    ⟨B,K,hB,hK,t,H.strict,H.time,hbk,Hausdorff.c1_of_hausdorff
      (fun i => (hB (t i)).enclosed.smooth) hK.enclosed.smooth hbk⟩,hs⟩

/-- Additional smooth convergence of the same solution to the limit
in Theorem 1 for p > n+1. -/
theorem theorem_1_smooth (hn : 2 ≤ n) (hp : (n:ℝ)+1 < p)
    (hg : ChristoffelMinkowski.Paper.Smooth g) (hφ₀ : ∀ u, 0 < g u)
    (he : Symmetric g)
    (hZ : InitialHypersurface Z) (h₀ : ∀ u, 0 < Embedding.support Z u)
    (hs : Symmetric (Embedding.support Z)) :
    ∃ D X ν L c, Solution p g Z D X ν ∧
      (∀ t ∈ D, Symmetric (Motion.support X t)) ∧
      C1Limit p g D X L c ∧ Symmetric (Embedding.support L) ∧
      FullLimit D X (Embedding.support L) ∧ Limit p g D X L c ∧
      GeometricSubsequence p g D X L c := by
  obtain ⟨D,X,ν,L,c,G,hX,H,hL⟩ := Image.theorem_1_c1
    (by omega) (by linarith [Nat.cast_nonneg (α:=ℝ) n]) hg hφ₀ he hZ h₀ hs
  exact ⟨D,X,ν,L,c,G,hX,H,hL,G.upgrade H (by omega) hp hg hφ₀ hZ h₀ (Or.inl ⟨hs,he⟩)⟩

/-- Additional smooth convergence to the unit sphere in Theorem 3. -/
theorem theorem_3_smooth (hn : 2 ≤ n) (hp : (n:ℝ)+1 < p)
    (hZ : InitialHypersurface Z) (h₀ : ∀ u, 0 < Embedding.support Z u)
    (hm : (∫ u : Sphere n, (1 / Embedding.support Z u ^ (1-p)) • u.val ∂dω n) = 0) :
    ∃ D X ν L c, Solution p (fun _ => 1) Z D X ν ∧
      C1Limit p (fun _ => 1) D X L c ∧ Embedding.support L = 1 ∧ FullLimit D X 1 := by
  obtain ⟨D,X,ν,L,c,G,H,he⟩ := Image.theorem_3_c1
    (by omega) (by linarith [Nat.cast_nonneg (α:=ℝ) n]) hZ h₀ hm
  have hc : Centered p (fun _ => 1) (Embedding.support Z) :=
    (centered_iff continuous_const (fun _ => one_pos) (Embedding.support Z).continuous h₀).mpr
      (by simpa only [one_mul] using hm)
  have hg : ChristoffelMinkowski.Paper.Smooth (fun _ : Sphere n => (1:ℝ)) :=
    fun _ => ⟨fun _ => 1,contDiffAt_const,Eventually.of_forall fun _ => rfl⟩
  have hp' : 1 < p := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  have h := G.upgrade H (by omega) hp hg (fun _ => one_pos) hZ h₀
    (Or.inr ⟨hc,Or.inr ⟨fun _ => rfl,hp'.ne'⟩⟩)
  exact ⟨D,X,ν,L,c,G,H,he,by rw [← he]; exact h.1⟩

end UnifiedFlow.Image
