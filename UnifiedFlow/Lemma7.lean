module

public import UnifiedFlow.Lemma7Estimate

/-! # Lemma 7. Lower bounds for the Gauss curvature -/

@[expose] public section
noncomputable section

open Set Metric Real ConvexBody Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open RadiiFlow

namespace UnifiedFlow.Polar

variable {n : ℕ} {D : Set ℝ} {t p : ℝ} {φ : Profile n}

variable {a b : ℝ} {f : Ambient n → ℝ}

/-- The initial density is bounded in terms of the initial support.
There is no choice of parametrization in this bound. -/
theorem bound_from_initial (H₀ : Profile n) :
    ∃ M : ℝ, ∀ {S : Profile n}, HasDensity n H₀ S →
      (∃ L > 0, ∀ u, S u ≤ L) → ∀ u, S u ≤ M := by
  by_cases h : ∃ S : Profile n, HasDensity n H₀ S ∧ ∃ L > 0, ∀ u, S u ≤ L
  · obtain ⟨S,hS,M,_,hM⟩ := h
    exact ⟨M,fun {_} hs _ => (hS.unique hs) ▸ hM⟩
  exact ⟨0,fun {S} hs hL => False.elim (h ⟨S,hs,hL⟩)⟩

/-- Lemma 7 for (1-2). The constants A and B are chosen before the
initial support and the interval. The positive lower bound C also
depends on the initial support. -/
theorem lemma_7 (hn : 0 < n) (p : ℝ) (hs : Newton.Smooth f)
    (hp : ∀ u : Sphere n, 0 < f u.val) (ha : 0 < a) (hb : 0 < b) :
    ∃ A > 0, ∃ B > 0, ∀ H₀ : Profile n, ∃ C > 0,
      ∀ {D : Set ℝ} {H S : ℝ → Profile n}, Motion.Window D →
      ExpandsOn n p (fun u => f u.val) D H S →
      (∀ t ∈ D, 0 < t → Local.SmoothOn t H) → H 0 = H₀ → ∀ T ∈ D,
      (∀ t ∈ Icc 0 T, ∀ u, H t u ∈ Icc a b) →
      ∀ u, C ≤ (S T u)⁻¹ ∧ (0 < T → (A + B*T^(-(n:ℝ)/(n+1)))⁻¹ ≤ (S T u)⁻¹) := by
  obtain ⟨A,hA,B,hB,h⟩ := density_estimates hn p hs hp ha hb
  refine ⟨A,hA,B,hB,fun H₀ => ?_⟩
  obtain ⟨M,hM⟩ := bound_from_initial H₀
  obtain ⟨Z,hZ,hz⟩ := h M
  refine ⟨Z⁻¹,inv_pos.mpr hZ,?_⟩
  intro D H S hD hf hg h₀ T hT hh u
  obtain ⟨P,he,hf'⟩ := of_expander hn hD hf hg
  have hh' (t) (ht : t ∈ Icc 0 T) (v) : P.h t v ∈ Icc a b := by
    rw [(he _ (hD.slab hT ht)).1]
    exact hh t ht v
  have hi : HasDensity n H₀ (P.S 0) := by
    rw [← h₀,← (he _ hD.start).1]
    exact (hf' _ hD.start).1
  obtain ⟨hu,hu'⟩ := hz P hD hf' (hM hi (P.initial_bound hD hs hp hf')) T hT hh' u
  rw [← (he T hT).2]
  exact ⟨inv_anti₀ ((P.B T).S_pos u) hu,fun ht => inv_anti₀ ((P.B T).S_pos u) (hu' ht)⟩

theorem density_continuous {T : ℝ} (hT : 0 < T) {H S : ℝ → Profile n}
    (hp : ∀ u, 0 < φ u) (hf : ExpandsOn n p φ (Icc 0 T) H S)
    (hs : Local.SmoothOn T H) (u : Directions n) :
    ContinuousOn (fun s => S s u) (Icc 0 T) := by
  obtain ⟨g,he,_,hg⟩ := hs
  have hc : ContDiffOn ℝ ∞ (fun t => H t u) (Icc 0 T) := by
    intro t ht
    have hc' : ContDiffWithinAt ℝ ∞ (fun t => g t u.val) (Icc 0 T) t :=
      (hg _ ht u).comp t (f := fun s => (s,u.val))
        (contDiffWithinAt_id.prodMk contDiffWithinAt_const) (fun _ hz => ⟨hz,mem_univ _⟩)
    simp_rw [he] at hc'
    exact hc'
  have hu := uniqueDiffOn_Icc hT
  have h₀ (s) (hz : s ∈ Icc 0 T) : 0 < φ u * H s u ^ (2-p) :=
    mul_pos (hp u) (Real.rpow_pos_of_pos ((hf s hz).2 u).1 _)
  have hc' := (hc.continuousOn_derivWithin hu (by simp)).div
    (continuousOn_const.mul (hc.continuousOn.rpow_const (p:=2-p)
      fun s hz => Or.inl ((hf _ hz).2 u).1.ne')) (fun s hz => (h₀ s hz).ne')
  refine hc'.congr (fun s hz => ?_)
  rw [Pi.div_apply,Pi.mul_apply,((hf _ hz).2 u).2.derivWithin (hu _ hz)]
  exact (eq_div_iff (h₀ s hz).ne').mpr (mul_comm _ _)

/-- The formulation on the closed interval [0,T] in the journal.
At T we pass to the limit from the left. -/
theorem lemma_7_closed (hn : 0 < n) (p : ℝ) (hs : Newton.Smooth f)
    (hp : ∀ u : Sphere n, 0 < f u.val) (ha : 0 < a) (hb : 0 < b) :
    ∃ A > 0, ∃ B > 0, ∀ H₀ : Profile n, ∃ C > 0,
      ∀ {T : ℝ} {H S : ℝ → Profile n}, 0 < T →
      ExpandsOn n p (fun u => f u.val) (Icc 0 T) H S → Local.SmoothOn T H →
      H 0 = H₀ → (∀ t ∈ Icc 0 T, ∀ u, H t u ∈ Icc a b) →
      ∀ t ∈ Icc 0 T, ∀ u, C ≤ (S t u)⁻¹ ∧
        (0 < t → (A + B*t^(-(n:ℝ)/(n+1)))⁻¹ ≤ (S t u)⁻¹) := by
  obtain ⟨A,hA,B,hB,h⟩ := lemma_7 hn p hs hp ha hb
  refine ⟨A,hA,B,hB,fun H₀ => ?_⟩
  obtain ⟨C,hC,hc⟩ := h H₀
  refine ⟨C,hC,?_⟩
  intro T H S hT hf hg h₀ hh t ht u
  have hs' (s) (hz : s ∈ Ico 0 T) (_ : 0 < s) : Local.SmoothOn s H := by
    obtain ⟨g,he,hr,hg'⟩ := hg
    have hi : Icc 0 s ⊆ Icc 0 T := Icc_subset_Icc_right hz.2.le
    exact ⟨g,he,hr,fun r h₁ v => (hg' _ (hi h₁) v).mono (prod_mono_left hi)⟩
  have hf' : ExpandsOn n p (fun u => f u.val) (Ico 0 T) H S := by
    intro s hz
    obtain ⟨h₁,h₂⟩ := hf s (Ico_subset_Icc_self hz)
    exact ⟨h₁,fun v => ⟨(h₂ v).1,(h₂ v).2.mono Ico_subset_Icc_self⟩⟩
  have hm (r) (hr : r ∈ Ico 0 T) := hc (Motion.Window.finite hT) hf' hs' h₀ r hr
    (fun s hs => hh s (Icc_subset_Icc_right hr.2.le hs)) u
  rcases ht.2.eq_or_lt with he|hl
  · subst t
    have hcont := density_continuous hT hp hf hg u
    have hu : 0 < S T u := (hf _ ht).1.pos le_rfl u
    have hlim : Tendsto (fun s => (S s u)⁻¹) (𝓝[<] T) (𝓝 (S T u)⁻¹) :=
      ((hcont T ht).tendsto.mono_left (nhdsWithin_le_of_mem
        (mem_of_superset (Ico_mem_nhdsLT hT) Ico_subset_Icc_self))).inv₀ hu.ne'
    refine ⟨ge_of_tendsto hlim ?_,fun _ => ?_⟩
    · filter_upwards [Ico_mem_nhdsLT hT] with s hz using (hm s hz).1
    have hlim' : ContinuousAt (fun s => (A + B*s^(-(n:ℝ)/(n+1)))⁻¹) T :=
      (continuousAt_const.add (continuousAt_const.mul
        (continuousAt_id.rpow_const (Or.inl hT.ne')))).inv₀ (show A + B*T^(-(n:ℝ)/(n+1)) ≠ 0 by positivity)
    apply le_of_tendsto_of_tendsto (hlim'.tendsto.mono_left nhdsWithin_le_nhds) hlim
    filter_upwards [Ioo_mem_nhdsLT hT] with s hz using (hm s ⟨hz.1.le,hz.2⟩).2 hz.1
  exact hm t ⟨ht.1,hl⟩

end UnifiedFlow.Polar
