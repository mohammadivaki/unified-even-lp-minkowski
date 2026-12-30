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

/-- Uniqueness removes the subsequence in the last paragraph of §4.2.
We compare the smooth subsequence already found with the unique limit
of the normalized bodies. The two descriptions of the motion agree until
the maximal lifetime, including when this lifetime is finite. -/
theorem Solution.full_after_selection {E : Set ℝ} {Y : ℝ → Surface n}
    {μ : ℝ → Sphere n → Sphere n} {L K : Surface n} {c d : ℝ}
    (G : Solution p g Z D X ν) (H : Limit p g D X L c)
    (J : Solution p g Z E Y μ) (hc : C1Limit p g E Y K d)
    (hn : 0 < n) (hp : -(n:ℝ)-1 < p)
    (hg : ChristoffelMinkowski.Paper.Smooth g) (hφ₀ : ∀ u, 0 < g u)
    (hZ : InitialHypersurface Z) (h₀ : ∀ u, 0 < Embedding.support Z u)
    (had : Admissible p g (Embedding.support Z)) :
    FullLimit D X (Embedding.support L) ∧ Embedding.support L = Embedding.support K := by
  have he : E = D := Set.Subset.antisymm
    (G.maximal.unique J.maximal.domain J.maximal.initial J.maximal.flow).1
    (J.maximal.unique G.maximal.domain G.maximal.initial G.maximal.flow).1
  subst E
  obtain ⟨_,hxy,_⟩ := G.maximal.unique J.maximal.domain J.maximal.initial J.maximal.flow
  have heq : (fun t : D => extend (Embedding.support (rescale (X t.val)))) =
      (fun t : D => extend (Embedding.support (rescale (Y t.val)))) := by
    funext t
    rw [hxy t.prop]
  have hall : Hausdorff.C1 atTop (fun t : D => extend (Embedding.support (rescale (X t.val))))
      (extend (Embedding.support K)) := by
    rw [heq]
    exact hc.converges
  obtain ⟨t,_,ht,hsub⟩ := H.converges
  have hlim : Embedding.support L = Embedding.support K := by
    ext u
    have hu := (Hausdorff.uniform_of_smooth hsub.1).tendsto_at u.prop
    have hv := (hall.1.tendsto_at u.prop).comp ht
    simpa only [extend_dir] using tendsto_nhds_unique hu hv
  obtain ⟨φ,s,z,a,r,_,F⟩ := G.estimates hn hp hg hφ₀ hZ h₀ had
  rw [← hlim] at hall
  exact ⟨F.upgrade_along (q:=id) (L:=L) ht hall,hlim⟩

/-- The even case p = 1 of Remark 10. We obtain the stationary
equation in §4.2. Uniqueness removes the subsequence. -/
theorem theorem_1_at_one (hn : 2 ≤ n)
    (hg : ChristoffelMinkowski.Paper.Smooth g) (hφ₀ : ∀ u, 0 < g u)
    (he : Symmetric g)
    (hZ : InitialHypersurface Z) (h₀ : ∀ u, 0 < Embedding.support Z u)
    (hs : Symmetric (Embedding.support Z)) :
    ∃ D X ν L c, Solution 1 g Z D X ν ∧
      (∀ t ∈ D, Symmetric (Motion.support X t)) ∧
      Limit 1 g D X L c ∧ GeometricSubsequence 1 g D X L c ∧
      Symmetric (Embedding.support L) ∧ FullLimit D X (Embedding.support L) := by
  have hp : -(n:ℝ)-1 < 1 := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  obtain ⟨φ,hφ,rfl⟩ := extend_weight hg
  have hn' : 0 < n := by omega
  obtain ⟨D,X,ν,s,z,a,r,h,F⟩ := existence hn' hp hφ hφ₀ hZ h₀ (Or.inl ⟨hs,he⟩)
  have hy : ∀ t, 0 ≤ t → Symmetric (supp z t) :=
    parity hn' le_rfl hφ hφ₀ (convex_Ici _) le_rfl (Trajectory.global F.solution.flow)
      he (by rwa [h]) F.solution.initial
  obtain ⟨L,c,hL,hE,hf,hG⟩ := F.section_4_1
  exact ⟨D,X,ν,L,c,F.result hφ,F.symmetric hy,hL,hG,hE hy,
    hf (one_even F.solution.evolution F.solution.estimates.some le_rfl hy)⟩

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
  by_cases hp1 : p = 1
  · subst p
    obtain ⟨D,X,ν,L,c,G,hX,hL,hG,hE,hf⟩ := theorem_1_at_one hn hg hφ₀ he hZ h₀ hs
    exact ⟨D,X,ν,L,c,G,hX,hL,hG,hE,fun _ => hf⟩
  have had : Admissible p g (Embedding.support Z) := Or.inl ⟨hs,he⟩
  obtain ⟨D,X,ν,t,L,c,G,_,_,hL,hG,H⟩ := Image.section_4_2_subsequence
    (by omega) hp hp1 hg hφ₀ hZ h₀ had
  refine ⟨D,X,ν,L,c,G,(H hs he).1,hL,hG,(H hs he).2,?_⟩
  intro h
  obtain ⟨E,Y,μ,K,d,J,_,hK,_⟩ := Image.theorem_1_c1 (by omega) (lt_of_le_of_ne h (Ne.symm hp1))
    hg hφ₀ he hZ h₀ hs
  exact (G.full_after_selection hL J hK (by omega) hp hg hφ₀ hZ h₀ had).1

/-- Theorem 2. No symmetry of the speed or the initial body is required. -/
theorem theorem_2 (hn : 2 ≤ n) (hp : -(n:ℝ)-1 < p) (hp' : p ≤ -(n:ℝ))
    (hg : ChristoffelMinkowski.Paper.Smooth g) (hφ₀ : ∀ u, 0 < g u)
    (hZ : InitialHypersurface Z) (h₀ : ∀ u, 0 < Embedding.support Z u)
    (hm : (∫ u : Sphere n, (1 / (g u * Embedding.support Z u ^ (1-p))) • u.val ∂dω n) = 0) :
    ∃ D X ν L c, Solution p g Z D X ν ∧
      Limit p g D X L c ∧ GeometricSubsequence p g D X L c := by
  have hp1 : p < 1 := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  obtain ⟨φ,hφ,rfl⟩ := extend_weight hg
  have hc := (centered_iff hφ.cont hφ₀ (Embedding.support Z).continuous h₀ (p := p)).mpr hm
  obtain ⟨D,X,ν,t,L,c,G,_,_,hL,hG,_⟩ := Image.section_4_2_subsequence
    (by omega) hp hp1.ne hg hφ₀ hZ h₀ (Or.inr ⟨hc,Or.inl hp'⟩)
  exact ⟨D,X,ν,L,c,G,hL,hG⟩

/-- Theorem 3. The volume normalization fixes the radius of the limiting sphere. -/
theorem theorem_3 (hn : 2 ≤ n) (hp : -(n:ℝ)-1 < p) (hp' : p ≠ 1)
    (hZ : InitialHypersurface Z) (h₀ : ∀ u, 0 < Embedding.support Z u)
    (hm : (∫ u : Sphere n, (1 / Embedding.support Z u ^ (1-p)) • u.val ∂dω n) = 0) :
    ∃ D X ν, Solution p (fun _ => 1) Z D X ν ∧ FullLimit D X 1 := by
  rcases lt_or_ge ((n:ℝ)+1) p with hsup|_
  · obtain ⟨D,X,ν,_,_,G,_,_,h⟩ := Image.theorem_3_smooth hn hsup hZ h₀ hm
    exact ⟨D,X,ν,G,h⟩
  have hg : ChristoffelMinkowski.Paper.Smooth (fun _ : Sphere n => (1:ℝ)) :=
    fun _ => ⟨fun _ => 1,contDiffAt_const,Eventually.of_forall fun _ => rfl⟩
  have hc : Centered p (fun _ => 1) (Embedding.support Z) :=
    (centered_iff continuous_const (fun _ => one_pos) (Embedding.support Z).continuous h₀).mpr
      (by simpa only [one_mul] using hm)
  have had : Admissible p (fun _ => 1) (Embedding.support Z) :=
    Or.inr ⟨hc,Or.inr ⟨fun _ => rfl,hp'⟩⟩
  obtain ⟨D,X,ν,t,L,c,G,_,_,hL,_,_⟩ := Image.section_4_2_subsequence
    (by omega) hp hp' hg (fun _ => one_pos) hZ h₀ had
  have hC : ∃ D X ν L c, Solution p (fun _ => 1) Z D X ν ∧
      C1Limit p (fun _ => 1) D X L c ∧ Embedding.support L = 1 := by
    rcases hp'.lt_or_gt with h | h
    · exact Image.theorem_3_below_one_c1 hn hp h hZ h₀ hm
    exact Image.theorem_3_c1 (by omega) h hZ h₀ hm
  obtain ⟨E,Y,μ,K,d,J,hK,he⟩ := hC
  obtain ⟨hall,heq⟩ := G.full_after_selection hL J hK (by omega) hp hg (fun _ => one_pos) hZ h₀ had
  rw [heq,he] at hall
  exact ⟨D,X,ν,G,hall⟩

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
