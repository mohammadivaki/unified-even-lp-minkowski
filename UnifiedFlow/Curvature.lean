module

public import UnifiedFlow.GRWLemma
public import UnifiedFlow.Lemma6
public import UnifiedFlow.Lemma7
public import RadiiFlow.UniformBounds

/-! # Uniform curvature bounds under two-sided support and density bounds -/

@[expose] public section
noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace UnifiedFlow

open RadiiFlow RadiiFlow.Estimates RadiiFlow.Parabolic

variable {n : ℕ} {z : ℝ → Spherical.Space n} {p : ℝ} {D : Set ℝ}

/-- The normalized estimate in §4. No lower bound on the exponent is required. -/
theorem classical_uniform_curvatures (hn : 0 < n)
    (f : Spherical.Space n) (hφ₀ : ∀ u, 0 < Spherical.Space.S n f u)
    (hD : Convex ℝ D) (h₀ : 0 ∈ D) (hi : ∀ s ∈ D, 0 < s → s ∈ interior D)
    (hc : ContinuousOn z D) (hd : DifferentiableOn ℝ z (interior D))
    (hf : NormalizedOn n p (Spherical.Space.S n f) D (supp z) (dens n z))
    {a b A d : ℝ} (ha : 0 < a) (hA : 0 < A) (hh : ∀ t ∈ D, 0 ≤ t → ∀ u,
      supp z t u ∈ Icc a b ∧ dens n z t u ∈ Icc A d) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ t ∈ D, 0 ≤ t → ∀ u r,
      PrincipalRadii (supp z t) u r → ∀ i, (r i)⁻¹ ∈ Icc C₁ C₂ := by
  exact GRW.normalized hn hφ₀ hD h₀ hi hc hd hf ha hA hh

/-- Lemma 8 for (1-2), with the estimates of Lemmas 6 and 7 stated
as bounds on Sₙ. The argument applies on open upper time intervals as
well by GRW.expanding. -/
theorem lemma_8_of_density (hn : 0 < n) {T : ℝ} (hT : 0 < T)
    (f : Spherical.Space n) (hφ : ∀ v, 0 < Spherical.Space.S n f v)
    (hc : ContinuousOn z (Icc 0 T)) (hd : DifferentiableOn ℝ z (Ioo 0 T))
    (hf : ExpandsOn n p (Spherical.Space.S n f) (Icc 0 T) (supp z) (dens n z))
    {a b A d : ℝ} (ha : 0 < a) (hA : 0 < A) (hh : ∀ t ∈ Icc 0 T, ∀ u,
      supp z t u ∈ Icc a b ∧ dens n z t u ∈ Icc A d) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ t ∈ Icc 0 T, ∀ u r,
      PrincipalRadii (supp z t) u r → ∀ i, (r i)⁻¹ ∈ Icc C₁ C₂ :=
  GRW.closed hn hT hφ hc hd hf ha hA hh

/-- Lemma 8 for any smooth solution of (1-2). Lemmas 6 and 7 supply
both bounds on the Gauss curvature before the maximum principle is
applied to the squared norm of the Weingarten map. -/
theorem lemma_8 (hn : 0 < n) {T : ℝ} (hT : 0 < T)
    {φ : Ambient n → ℝ} (hφ : Newton.Smooth φ) (hp : ∀ u : Sphere n, 0 < φ u.val)
    (hc : ContinuousOn z (Icc 0 T)) (hd : DifferentiableOn ℝ z (Ioo 0 T))
    (hf : ExpandsOn n p (fun u => φ u.val) (Icc 0 T) (supp z) (dens n z))
    (hs : Local.SmoothOn T (supp z)) {l R : ℝ} (hl : 0 < l)
    (h : ∀ t ∈ Icc 0 T, ∀ u, supp z t u ∈ Icc l R) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ t ∈ Icc 0 T, ∀ u r,
      PrincipalRadii (supp z t) u r → ∀ i, (r i)⁻¹ ∈ Icc C₁ C₂ := by
  obtain ⟨C,hC,h₁⟩ := lemma_6 hn hT hf hφ.cont hp hc hd hl h
  obtain ⟨v⟩ := directions_nonempty n
  have hR := hl.trans_le ((h T (right_mem_Icc.mpr hT.le) v).1.trans (h T (right_mem_Icc.mpr hT.le) v).2)
  obtain ⟨_,_,_,_,hu⟩ := Polar.lemma_7_closed hn p hφ hp hl hR
  obtain ⟨c,hc',h₂⟩ := hu (supp z 0)
  have he := h₂ hT hf hs rfl h
  obtain ⟨f,hf'⟩ := datum_lift hφ
  have hg : ExpandsOn n p (Spherical.Space.S n f) (Icc 0 T) (supp z) (dens n z) := by
    rw [hf']; exact hf
  have hb (t) (h₀ : t ∈ Icc 0 T) (u) :
      supp z t u ∈ Icc l R ∧ dens n z t u ∈ Icc C⁻¹ c⁻¹ :=
    ⟨h t h₀ u,(inv_le_comm₀ hC ((hf t h₀).1.pos le_rfl u)).mpr (h₁ t h₀ u),
      (le_inv_comm₀ ((hf t h₀).1.pos le_rfl u) hc').mpr (he t h₀ u).1⟩
  exact lemma_8_of_density hn hT f (by rw [hf']; exact hp) hc hd hg hl (inv_pos.mpr hC) hb

end UnifiedFlow
