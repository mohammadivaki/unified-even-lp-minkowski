module

public import UnifiedFlow.GRWUniform

/-! # Lemma 8 and the normalized curvature bound in §4 -/

@[expose] public section
noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open RadiiFlow RadiiFlow.Estimates RadiiFlow.Estimates.Least RadiiFlow.Gauss
open RadiiFlow.EvolutionTensor Spherical.Newton Homotopy Parabolic

namespace UnifiedFlow.GRW



variable {n : ℕ} {D : Set ℝ} {z : ℝ → Spherical.Space n}
    {p a b A d T : ℝ} {f : Spherical.Space n}

theorem normalized (hn : 0 < n) (hφ : ∀ v, 0 < Spherical.Space.S n f v)
    (hD : Convex ℝ D) (h₀ : 0 ∈ D) (hi : ∀ s ∈ D, 0 < s → s ∈ interior D)
    (hc : ContinuousOn z D) (hd : DifferentiableOn ℝ z (interior D))
    (hf : NormalizedOn n p (Spherical.Space.S n f) D (supp z) (dens n z))
    (ha : 0 < a) (hA : 0 < A) (hh : ∀ t ∈ D, 0 ≤ t → ∀ u,
      supp z t u ∈ Icc a b ∧ dens n z t u ∈ Icc A d) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ t ∈ D, 0 ≤ t → ∀ u r,
      PrincipalRadii (supp z t) u r → ∀ i, (r i)⁻¹ ∈ Icc C₁ C₂ := by
  obtain ⟨X,hx⟩ := slices_of_density (z:=z) h₀ (fun t ht => (hf t ht).1)
    (fun t ht u => ((hf t ht).2 u).1)
  let η (t) := eta (Spherical.Space.S n f) (supp z t) (dens n z t)
  have he : Motion z p f η D := fun t ht u =>
    (((hf t (interior_subset ht)).2 u).2.hasDerivAt (mem_interior_iff_mem_nhds.mp ht))
  obtain ⟨v⟩ := directions_nonempty n
  have hb := ha.trans_le ((hh _ h₀ le_rfl v).1.1.trans (hh _ h₀ le_rfl v).1.2)
  obtain ⟨_,N,_,hN,hη⟩ := eta_from_bounds le_rfl (Spherical.Space.S n f).continuous hφ hf ha hb
    (fun t ht ht₀ u => (hh t ht ht₀ u).1)
  exact principal_bounds hn hx h₀ hA (fun t ht ht₀ u => (hh t ht ht₀ u).2)
    (uniform hn hx he hφ hD h₀ hi hc hd ha hA hN.le (fun t ht ht₀ => (hη _ ht ht₀).2) hh)

/-- The a priori bound of Lemma 8 after the estimates of Lemmas 6 and 7. -/
theorem expanding (hn : 0 < n) (hφ : ∀ v, 0 < Spherical.Space.S n f v)
    (hD : Convex ℝ D) (h₀ : 0 ∈ D) (hi : ∀ s ∈ D, 0 < s → s ∈ interior D)
    (hc : ContinuousOn z D) (hd : DifferentiableOn ℝ z (interior D))
    (hf : ExpandsOn n p (Spherical.Space.S n f) D (supp z) (dens n z))
    (ha : 0 < a) (hA : 0 < A) (hh : ∀ t ∈ D, 0 ≤ t → ∀ u,
      supp z t u ∈ Icc a b ∧ dens n z t u ∈ Icc A d) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ t ∈ D, 0 ≤ t → ∀ u r,
      PrincipalRadii (supp z t) u r → ∀ i, (r i)⁻¹ ∈ Icc C₁ C₂ := by
  obtain ⟨X,hx⟩ := slices_of_density (z:=z) h₀ (fun t ht => (hf t ht).1)
    (fun t ht u => ((hf t ht).2 u).1)
  have he : Motion z p f (fun _ => 0) D := by
    intro t ht u
    rw [mul_zero,sub_zero]
    exact (((hf t (interior_subset ht)).2 u).2.hasDerivAt (mem_interior_iff_mem_nhds.mp ht))
  exact principal_bounds hn hx h₀ hA (fun t ht ht₀ u => (hh t ht ht₀ u).2)
    (uniform hn hx he hφ hD h₀ hi hc hd ha hA le_rfl (fun _ _ _ => le_rfl) hh)

/-- The closed time interval in Lemma 8. The differential estimate is
applied before T and at T the bound follows by continuity. -/
theorem closed (hn : 0 < n) (hT : 0 < T) (hφ : ∀ v, 0 < Spherical.Space.S n f v)
    (hc : ContinuousOn z (Icc 0 T)) (hd : DifferentiableOn ℝ z (Ioo 0 T))
    (hf : ExpandsOn n p (Spherical.Space.S n f) (Icc 0 T) (supp z) (dens n z))
    (ha : 0 < a) (hA : 0 < A) (hh : ∀ t ∈ Icc 0 T, ∀ u,
      supp z t u ∈ Icc a b ∧ dens n z t u ∈ Icc A d) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ t ∈ Icc 0 T, ∀ u r,
      PrincipalRadii (supp z t) u r → ∀ i, (r i)⁻¹ ∈ Icc C₁ C₂ := by
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have h₀ : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,hT.le⟩
  obtain ⟨X,hx⟩ := slices_of_density (z:=z) h₀ (fun t ht => (hf t ht).1)
    (fun t ht u => ((hf t ht).2 u).1)
  have hs : Ico (0:ℝ) T ⊆ Icc 0 T := Ico_subset_Icc_self
  have hy : Slices z (Ico 0 T) X :=
    ⟨fun _ ht => hx.strict _ (hs ht),fun _ ht => hx.graph _ (hs ht),fun _ ht => hx.density _ (hs ht)⟩
  have he : Motion z p f (fun _ => 0) (Ico 0 T) := by
    intro t ht u
    rw [mul_zero,sub_zero]
    have hu := interior_mono hs ht
    exact (((hf t (interior_subset hu)).2 u).2.hasDerivAt (mem_interior_iff_mem_nhds.mp hu))
  have hi (s) (hst : s ∈ Ico 0 T) (hs : 0 < s) : s ∈ interior (Ico 0 T) := by
    rw [interior_Ico]; exact ⟨hs,hst.2⟩
  obtain ⟨L,hL,hb⟩ := uniform hn hy he hφ (convex_Ico _ _) ⟨le_rfl,hT⟩ hi
    (hc.mono hs) (by rwa [interior_Ico]) ha hA le_rfl (fun _ _ _ => le_rfl)
    (fun t ht _ => hh t (hs ht))
  have hc' (u : Directions n) : ContinuousOn (fun s => curvatureSq X (s,u)) (closure (Ico 0 T)) := by
    rw [closure_Ico hT.ne]
    exact (hx.continuous hc).comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hu => ⟨hu,mem_univ _⟩)
  have hd' (t) (ht : t ∈ Icc 0 T) (u) : curvatureSq X (t,u) ≤ L :=
    le_on_closure (fun s hs => hb s hs hs.1 u) (hc' u) continuousOn_const
      (show t ∈ closure (Ico 0 T) by rwa [closure_Ico hT.ne])
  obtain ⟨m,M,hm,hM,h⟩ := principal_bounds hn hx h₀ hA (fun t ht _ u => (hh t ht u).2)
    ⟨L,hL,fun t ht _ => hd' t ht⟩
  exact ⟨m,M,hm,hM,fun t ht => h t ht ht.1⟩

end UnifiedFlow.GRW
