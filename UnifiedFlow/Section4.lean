module

public import UnifiedFlow.ShortSolutions
public import UnifiedFlow.Lemma7

@[expose] public section
noncomputable section
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

open RadiiFlow
namespace UnifiedFlow
open Parabolic WindowEstimate
variable {n : ℕ} {p t l R : ℝ} {D : Set ℝ} {φ s : Ambient n → ℝ}
    {z : ℝ → Spherical.Space n} {a r : ℝ → ℝ} {hn : 0 < n}
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 200000

/-- Lemma 7 applied at δ/2 in the rescaled solutions of Section 4.2.
Near time zero, only the estimate for the first rescaled solution is needed. -/
theorem Started.normalized_density (F : Started hn p φ z)
    (hφ : Newton.Smooth φ) (hs : Newton.Smooth s) (hpos : ∀ u : Sphere n, 0 < s u.val)
    (hl : 0 < l) (hh : ∀ t, 0 ≤ t → ∀ u, supp z t u ∈ Icc l R) :
    ∃ Q : ℝ, 0 < Q ∧ ∀ t, 0 ≤ t → ∀ u, dilation (supp z t)^n * dens n z t u ≤ Q := by
  obtain ⟨D,a,r,U⟩ := F.unscale hs hpos
  let H := stretched a r (supp z)
  let S := stretched (fun t => a t ^ n) r (dens n z)
  obtain ⟨δ,hδ,hi⟩ := F.short_solutions U hφ hl hh
  obtain ⟨u⟩ := directions_nonempty n
  have hR := hl.trans_le ((hh 0 le_rfl u).1.trans (hh 0 le_rfl u).2)
  obtain ⟨A,hA,B,hB,h⟩ := Polar.lemma_7 hn p hφ F.evolution.posφ (div_pos hl hR)
    (show 0 < 2*(R/l) by positivity)
  let H₀ (t) := hbar p (dilation (H t)) t H 0
  obtain ⟨C,hC,hc⟩ := h (H₀ 0)
  let Q := A + B*(δ/2)^(-(n:ℝ)/(n+1))
  have hQ : 0 < Q := by unfold Q; positivity
  refine ⟨max Q C⁻¹,lt_max_of_lt_left hQ,?_⟩
  intro t ht w
  obtain ⟨y,hy,v,hv,hor,hf,hb⟩ := hi t ht
  change Slice p (l/R) (R/l) δ (restrictSphere φ) H S y at hf
  have hv' : ∀ s ∈ Icc 0 v, ∀ u, hbar p (dilation (H y)) y H s u ∈ Icc (l/R) (2*(R/l)) :=
    fun s hs => hf.bounds _ ⟨hs.1,hs.2.trans_lt hv.2⟩
  have hσ := (hf.equation v hv).1.pos le_rfl w
  apply (hb w).trans
  rcases hor with rfl|rfl
  · obtain ⟨_,_,hd⟩ := h (H₀ y)
    have h' := (hd (Motion.Window.finite hδ) hf.equation hf.smooth rfl _ hv hv' w).2 (half_pos hδ)
    exact ((inv_le_inv₀ hQ hσ).mp h').trans (le_max_left _ _)
  · have h' := (hc (Motion.Window.finite hδ) hf.equation hf.smooth rfl _ hv hv' w).1
    exact ((le_inv_comm₀ hσ hC).mpr h').trans (le_max_right _ _)


theorem Started.density_upper (F : Started hn p φ z)
    (hφ : Newton.Smooth φ) (hs : Newton.Smooth s) (hpos : ∀ u : Sphere n, 0 < s u.val)
    (hl : 0 < l) (hh : ∀ t, 0 ≤ t → ∀ u, supp z t u ∈ Icc l R) :
    ∃ Q : ℝ, 0 < Q ∧ ∀ t, 0 ≤ t → ∀ u, dens n z t u ≤ Q := by
  obtain ⟨Q,hQ,h⟩ := F.normalized_density hφ hs hpos hl hh
  obtain ⟨v⟩ := directions_nonempty n
  have hR := hl.trans_le ((hh 0 le_rfl v).1.trans (hh 0 le_rfl v).2)
  let c := l/R/R
  have hc : 0 < c := by unfold c; positivity
  refine ⟨Q/c^n,by positivity,?_⟩
  intro t ht u
  have hd := dilation_pos (F.volume_positive ht)
  have he := (normalized_bounds (h:=Spherical.Space.S n (z t)) hl (hh t ht) u).1
  have ha : c ≤ dilation (supp z t) := (div_le_iff₀ hR).mpr
    (he.trans (mul_le_mul_of_nonneg_left (hh t ht u).2 hd.le))
  rw [le_div_iff₀ (pow_pos hc _),mul_comm]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc.le ha _)
    ((F.evolution.motion _ ht).1.pos le_rfl u).le).trans (h t ht u)

end UnifiedFlow
