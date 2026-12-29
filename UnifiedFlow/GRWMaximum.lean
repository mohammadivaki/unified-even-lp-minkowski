module

public import UnifiedFlow.GRWBound

/-! # Uniform bounds from the maximum principle -/

@[expose] public section
noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open RadiiFlow RadiiFlow.Estimates RadiiFlow.Estimates.Least RadiiFlow.Gauss
open RadiiFlow.EvolutionTensor Spherical.Newton Homotopy Parabolic

namespace UnifiedFlow.GRW



variable {n : ℕ} {D : Set ℝ} {z : ℝ → Spherical.Space n} {X : ℝ → Body n}
    {p a b A q N C t : ℝ} {f w : Spherical.Space n} {η : ℝ → ℝ} (u : Directions n)

def bound (n : ℕ) (p C a q N A : ℝ) :=
  max (2 * max 1 A⁻¹) (limit n p C a q N)

theorem at_maximum (hn : 0 < n)
    (hx : Slices z D X) (ht : t ∈ interior D) (ht₀ : 0 < t)
    (hz : HasDerivAt z w t) (hf : Motion z p f η D)
    (hφ : ∀ v, 0 < Spherical.Space.S n f v) (hw : WeightBound p f C)
    (hC : 0 < C) (ha : 0 < a) (hq : 0 < q) (hA : 0 < A)
    (hh : a ≤ supp z t u) (hv : q ≤ speedAt (X t) u p f) (hd : A ≤ dens n z t u)
    (hN : 0 ≤ N) (he : η t ≤ N)
    (hm : ∀ x ∈ slab (Directions n) t, test z X (C+2) x ≤ test z X (C+2) (t,u)) :
    curvatureSq X (t,u) ≤ (n:ℝ) * (bound n p C a q N A)^2 := by
  let j : Fin n := ⟨0,hn⟩
  let _ : Nonempty (Fin n) := ⟨j⟩
  have htD := interior_subset ht
  let B := X t
  have hs : B.Strict := hx.strict _ htD
  have h : Hom B.s := hx.hom htD
  have ho : Antitone (κ B u) := fun i k hik => by
    simpa [κ] using one_div_le_one_div_of_le (hs u i) (B.ordered u hik)
  have hk (i) := k_pos B u i hs
  have hc : κ B u j ≤ bound n p C a q N A := by
    rcases corollary_14 (1/2) (κ B u) (row (H₁ B u)) hk ho (by norm_num) j rfl with hall|hbal
    · have h₀ (i : Fin n) : κ B u j / 2 ≤ κ B u i := by
        rcases (show j ≤ i from Nat.zero_le _).eq_or_lt with hh|hi
        · rw [← hh]; linarith only [hk j]
        · exact (hall i hi).le
      rw [← hx.density _ htD] at hd
      exact (first_case B u j hs hA hd h₀).trans (le_max_left _ _)
    · have h₀ (v) : Real.log (W (κ B v)) / 2 - (C+2)*Real.log (B.s v.val) ≤
          Real.log (W (κ B u)) / 2 - (C+2)*Real.log (B.s u.val) := by
        unfold B
        rw [hx.supp_eq htD,hx.supp_eq htD]
        exact hm (t,v) ⟨⟨ht₀.le,le_rfl⟩,mem_univ _⟩
      have hl (i) := (spatial_contact B u i h hs h₀).2
      have hu := at_max u hx ht ht₀ hz hf (α:=C+2) (fun s hi => hm (s,u) ⟨hi,mem_univ _⟩)
      rw [← hx.supp_eq htD] at hh
      have ht' := trace_bound B u j h hs hφ hw hC ha hq hh hv hN he hu hl hbal
      have hs' : κ B u j ≤ trace B u :=
        Finset.single_le_sum (f:=κ B u) (fun i _ => (hk i).le) (Finset.mem_univ _)
      exact hs'.trans (ht'.trans (le_max_right _ _))
  have hs' := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    pow_le_pow_left₀ (hk i).le ((ho (show j ≤ i from Nat.zero_le _)).trans hc) 2
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs'
  exact hs'

/-- Apply the maximum principle on every compact subinterval. The
initial maximum is retained as a separate constant in place of rescaling
the support function in (3-11). -/
theorem logarithmic_bound (hn : 0 < n)
    (hx : Slices z D X) (hf : Motion z p f η D)
    (hφ : ∀ v, 0 < Spherical.Space.S n f v)
    (hD : Convex ℝ D) (h₀ : 0 ∈ D) (hi : ∀ s ∈ D, 0 < s → s ∈ interior D)
    (hc : ContinuousOn z D) (hd : DifferentiableOn ℝ z (interior D))
    (ha : 0 < a) (hq : 0 < q) (hA : 0 < A) (hN : 0 ≤ N)
    (he : ∀ t ∈ D, 0 ≤ t → η t ≤ N)
    (hh : ∀ t ∈ D, 0 ≤ t → ∀ u,
      supp z t u ∈ Icc a b ∧ A ≤ dens n z t u ∧ q ≤ speedAt (X t) u p f) :
    ∃ L : ℝ, 0 < L ∧ ∀ t ∈ D, 0 ≤ t → ∀ u, curvatureSq X (t,u) ≤ L := by
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨C,hC,hw⟩ := weight_bound p f hφ
  let α := C+2
  have hα : 0 ≤ α := by unfold α; positivity
  let F := test z X α
  have hf' : ContinuousOn F (D ×ˢ univ) := hx.test_cont hc
  have hc' : Continuous (fun u => F (0,u)) :=
    hf'.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ⟨h₀,mem_univ _⟩)
  obtain ⟨L,hL⟩ := isCompact_univ.bddAbove_image hc'.continuousOn
  let R := (n:ℝ) * (bound n p C a q N A)^2
  let M := max L (Real.log R / 2 - α * Real.log a)
  refine ⟨Real.exp (2 * (M + α * Real.log b)),Real.exp_pos _,?_⟩
  intro T hT hT₀ v
  have hsub := hD.ordConnected.out h₀ hT
  have h₁ : (T,v) ∈ slab (Directions n) T := ⟨⟨hT₀,le_rfl⟩,mem_univ _⟩
  obtain ⟨⟨t,u⟩,ht,hmax⟩ := (slab_compact _ _).exists_isMaxOn ⟨_,h₁⟩
    (hf'.mono (prod_mono_left hsub))
  have htD : t ∈ D := hsub ht.1
  have hu : F (t,u) ≤ M := by
    rcases (show 0 ≤ t from ht.1.1).eq_or_lt with ht'|ht'
    · subst t
      exact (show F (0,u) ≤ L from hL ⟨u,mem_univ _,rfl⟩).trans (le_max_left _ _)
    have htI := hi _ htD ht'
    obtain ⟨hs,hσ,hv⟩ := hh _ htD ht'.le u
    have hm : curvatureSq X (t,u) ≤ R :=
      at_maximum u hn hx htI ht' (hd.differentiableAt
        (isOpen_interior.mem_nhds htI)).hasDerivAt hf hφ hw hC ha hq hA hs.1 hv hσ hN
        (he _ htD ht'.le) (fun x hx' => hmax ⟨⟨hx'.1.1,hx'.1.2.trans ht.1.2⟩,hx'.2⟩)
    exact (sub_le_sub (div_le_div_of_nonneg_right
      (Real.log_le_log (hx.W_pos htD u) hm) (by norm_num : (0:ℝ) ≤ 2))
      (mul_le_mul_of_nonneg_left (Real.log_le_log ha hs.1) hα)).trans (le_max_right _ _)
  have h₂ : Real.log (curvatureSq X (T,v))/2 - α * Real.log (supp z T v) ≤ M :=
    (hmax h₁).trans hu
  have hs := (hh _ hT hT₀ v).1
  have h₃ := mul_le_mul_of_nonneg_left (Real.log_le_log (ha.trans_le hs.1) hs.2) hα
  rw [← Real.log_le_iff_le_exp (hx.W_pos hT v)]
  linarith only [h₂,h₃]

end UnifiedFlow.GRW
