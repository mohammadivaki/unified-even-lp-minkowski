module
public import UnifiedFlow.BoundsCenter
public import UnifiedFlow.Volume
public import RadiiFlow.Trajectory

/-! # The uniform support estimate (4-1)

We use the entropy normalization of the support equation before the
dilation by volume. The fixed moment and the lower bound for volume
yield the diameter estimate. In the symmetric case it remains to bound
the width from below. In the other two cases we use the first moment.
-/

@[expose] public section
noncomputable section

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow
open RadiiFlow.Entropy RadiiFlow.Parabolic

namespace UnifiedFlow
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000

variable {n : ℕ} {p a : ℝ} {D : Set ℝ} {z : ℝ → Spherical.Space n}

namespace Bounds
variable {φ : Profile n} {h σ : ℝ → Profile n}

theorem slice_bounds (hn : 0 < n) (hp : -(n:ℝ)-1 < p) (ha : 0 < a)
    (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u)
    (hs : ∀ t ∈ D, ∃ K, Slice p a φ K (h t))
    (hcases : (∀ t ∈ D, ∀ u, h t (-u) = h t u) ∨ p ≤ -(n:ℝ) ∨ (φ = (fun _ => 1) ∧ p ≠ 1)) :
    ∃ r R : ℝ, 0 < r ∧ ∀ t ∈ D, ∀ u, h t u ∈ Icc r R := by
  obtain ⟨R,hR,hr⟩ := diameter hn hp ha hφ hφ₀
  obtain ⟨b,hb,hw⟩ := width_lower hR ha n
  rcases hcases with he|hl|⟨rfl,hp'⟩
  · refine ⟨b/2,R,half_pos hb,?_⟩
    intro t ht u
    obtain ⟨K,H⟩ := hs t ht
    have hu := hr K _ H
    have hl := hw K _ H.interior H.vol H.supp H.pos hu u
    rw [Support.width,he t ht u] at hl
    exact ⟨by linarith,hu _⟩
  · obtain ⟨r,hp',h⟩ := weighted_center_lower (a := a) hR hb hl hφ hφ₀
    refine ⟨r,R,hp',?_⟩
    intro t ht u
    obtain ⟨K,H⟩ := hs t ht
    have hu := hr K _ H
    exact ⟨h K _ H hu (hw K _ H.interior H.vol H.supp H.pos hu) u,hu _⟩
  · obtain ⟨r,hr',h⟩ := constant_center_lower n hR ha hp'
    refine ⟨r,R,hr',?_⟩
    intro t ht u
    obtain ⟨K,H⟩ := hs t ht
    have hu := hr K _ H
    exact ⟨h K _ H hu u,hu _⟩

theorem normalized_slices (hn : 0 < n) (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u)
    (hc : Convex ℝ D) (h₀ : 0 ∈ D) (ht : D ⊆ Ici 0)
    (hy : SmoothPath D h) (H : NormalizedOn n p φ D h σ)
    (hm : moment (dω n) φ p (h 0) = mass (dω n) φ)
    (hl : p = 0 → logMoment (dω n) φ (h 0) = 0) (hinit : Centered p φ (h 0)) :
    0 < V (h 0) ∧ ∀ t ∈ D, ∃ K, Slice p (V (h 0)) φ K (h t) := by
  let : Nonempty (Sphere n) := directions_nonempty n
  have E := flow_of_normalized hn le_rfl hφ hφ₀ hy H
  have hlift (s : ℝ) (hs : s ∈ D) :
      ∃ y : Spherical.Space n, ⇑(Spherical.Space.S n y) = h s := by
    obtain ⟨y,_,_,he⟩ := hy
    exact ⟨y s,he s hs⟩
  have hv (s : ℝ) (hs : s ∈ D) : ((n:ℝ)+1) * V (h s) = mixed (dω n) (h s) (σ s) :=
    integral_volume (hlift s hs) (E.posh s hs) (H s hs).1
  have hd : 0 < (n:ℝ)+1 := by positivity
  have hM := mass_pos (dω n) hφ hφ₀
  constructor
  · apply pos_of_mul_pos_right _ hd.le
    rw [hv 0 h₀]
    exact mixed_pos _ (slice_cont E.conth h₀) (E.posh _ h₀) (slice_cont E.contσ h₀)
      ((H _ h₀).1.pos le_rfl)
  intro t htd
  have ht₀ := ht htd
  have hvol : V (h 0) ≤ V (h t) := by
    apply le_of_mul_le_mul_left _ hd
    rw [hv 0 h₀,hv t htd]
    apply (div_le_div_iff_of_pos_right hM).mp
    exact initial_eta_le hn le_rfl hφ hφ₀ hc h₀ hy H hm htd ht₀
  have hh := E.posh t htd
  obtain ⟨B,hB,hf,_⟩ := support_of_profile (hlift t htd) hh (H t htd).1
  refine ⟨Introduction.supportBody B,Introduction.supportBody_inside B,?_,?_,hh,?_,?_,?_⟩
  · rw [← hf] at hvol
    exact hvol
  · rw [← hf]
    exact B.body_support hB
  · exact centered_preserved hn hc h₀ hy (fun s hs => (H s hs).1) E hinit htd ht₀
  · exact moment_conserved E ht₀ (hc.ordConnected.out h₀ htd) hm
  · intro hp
    subst p
    rw [logMoment_conserved E ht₀ (hc.ordConnected.out h₀ htd)]
    exact hl rfl

end Bounds

/-- The uniform estimate (4-1) in the normalization fixing the weighted
moment, with the logarithmic normalization for p = 0. -/
theorem support_bounds {φ : Ambient n → ℝ} (hn : 0 < n) (hp : -(n:ℝ)-1 < p)
    (hφ : Newton.Smooth φ) (hφ₀ : ∀ u : Sphere n, 0 < φ u.val)
    (hc : Convex ℝ D) (h₀ : 0 ∈ D) (F : Trajectory n p φ D z)
    (hm : moment (dω n) (fun u => φ u.val) p (supp z 0) = mass (dω n) (fun u => φ u.val))
    (hl : p = 0 → logMoment (dω n) (fun u => φ u.val) (supp z 0) = 0)
    (hcases : (∀ t ∈ D, ∀ u : Sphere n, supp z t (-u) = supp z t u) ∧
        (∀ u : Sphere n, φ (-u.val) = φ u.val) ∨
      Centered p (fun u => φ u.val) (supp z 0) ∧
        (p ≤ -(n:ℝ) ∨ ((∀ u : Sphere n, φ u.val = 1) ∧ p ≠ 1))) :
    ∃ a b : ℝ, 0 < a ∧ ∀ t ∈ D, ∀ u, supp z t u ∈ Icc a b := by
  have hinit : Centered p (fun u => φ u.val) (supp z 0) := by
    rcases hcases with ⟨he,hφe⟩|⟨hi,_⟩
    · exact centered_of_even p hφe (he 0 h₀)
    · exact hi
  have hy : SmoothPath D (supp z) := ⟨z,F.cont,F.diff hφ,fun _ _ => rfl⟩
  obtain ⟨hv,hs⟩ := Bounds.normalized_slices hn hφ.cont hφ₀ hc h₀ F.times hy F.eqn hm hl hinit
  refine Bounds.slice_bounds hn hp hv hφ.cont hφ₀ hs ?_
  rcases hcases with ⟨he,_⟩|⟨_,h|⟨h,hp'⟩⟩
  · exact Or.inl he
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨funext h,hp'⟩)

end UnifiedFlow
