module

public import UnifiedFlow.Started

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

namespace Started
variable (F : Started hn p φ z)
include F

theorem volume_positive (ht : 0 ≤ t) : 0 < V (supp z t) := by
  let : Nonempty (Sphere n) := directions_nonempty _
  have E := F.evolution
  have hh (u) : 0 < supp z t u := ((E.motion t ht).2 u).1
  have hs : HasDensity n (supp z t) (dens n z t) := (E.motion t ht).1
  have hm := Entropy.mixed_pos (dω n) (Spherical.Space.S n (z t)).continuous
    hh (Orbit.density_cont (Orbit.Model n hn) (z t)) (hs.pos le_rfl)
  change 0 < Entropy.mixed (dω n) (supp z t) (dens n z t) at hm
  rw [← integral_volume ⟨z t,rfl⟩ hh hs] at hm
  exact pos_of_mul_pos_right hm (by positivity)

theorem volume_cont :
    ContinuousOn (fun t => V (supp z t)) (Ici 0) := by
  have hc := (Orbit.volume_cont (Orbit.Model n hn) univ).comp F.evolution.cont (mapsTo_univ _ _)
  apply (hc.div_const ((n:ℝ)+1)).congr
  intro t ht
  exact (eq_div_iff (by positivity : (n:ℝ)+1 ≠ 0)).mpr
    ((mul_comm _ _).trans (integral_volume ⟨z t,rfl⟩
      (fun u => ((F.evolution.motion t ht).2 u).1) (F.evolution.motion t ht).1))

theorem dilation_eq (U : Unscale n p φ s z D a r) (ht : t ∈ D) :
    dilation (stretched a r (supp z) t) * a (r t) = dilation (supp z (r t)) :=
  dilation_scale (x := z (r t)) (fun u => ((F.evolution.motion _ (U.maps ht)).2 u).1)
    (F.evolution.motion _ (U.maps ht)).1 (F.volume_positive (U.maps ht)) (U.pos _)

theorem short_solutions (U : Unscale n p φ s z D a r)
    (hφ : Newton.Smooth φ) (hl : 0 < l)
    (hh : ∀ t, 0 ≤ t → ∀ u, supp z t u ∈ Icc l R) :
    let H := stretched a r (supp z)
    let S := stretched (fun t => a t ^ n) r (dens n z)
    ∃ δ : ℝ, 0 < δ ∧ ∀ u : ℝ, 0 ≤ u → ∃ t ∈ D, ∃ v ∈ Ico 0 δ,
      (v = δ/2 ∨ t = 0) ∧ Slice p (l/R) (R/l) δ (restrictSphere φ) H S t ∧
      ∀ w, dilation (supp z u)^n * dens n z u w ≤ sbar p (dilation (H t)) t S v w := by
  intro H S
  have hD := U.domain
  have hf := expands U F
  have hp := F.evolution.posφ
  obtain ⟨ch,cs⟩ := joint U F
  have hex := unbounded U F hl (fun t ht u => (hh t ht u).1)
  have hv (t) (ht : t ∈ D) : 0 < V (H t) := by
    have h := F.evolution.motion _ (U.maps ht)
    exact (mul_pos (pow_pos (U.pos (r t)) (n+1)) (F.volume_positive (U.maps ht))).trans_eq
      (V_scale (x := z (r t)) (fun v => (h.2 v).1) h.1 (U.pos _)).symm
  obtain ⟨u⟩ := directions_nonempty n
  have hR := hl.trans_le ((hh 0 le_rfl u).1.trans (hh 0 le_rfl u).2)
  have h₀ (t) (ht : t ∈ D) (v) : dilation (H t) * H t v ∈ Icc (l/R) (R/l) := by
    change dilation (stretched a r (supp z) t) * (a (r t) * supp z (r t) v) ∈ _
    rw [← mul_assoc,F.dilation_eq U ht]
    exact normalized_bounds (h:=Spherical.Space.S n (z (r t))) hl (hh _ (U.maps ht)) v
  obtain ⟨δ,hδ,hi⟩ := slice_family hD hf F.evolution.contφ hp ch cs
    (fun _ ht => smooth U F hφ ht) hex hv (div_pos hR hl) h₀

  have hc : ContinuousOn (fun t => dilation (H t)) D := by
    have hc' : ContinuousOn (fun t => dilation (supp z t)) (Ici 0) :=
      (continuousOn_const.div F.volume_cont (fun _ ht => (F.volume_positive ht).ne')).rpow_const
        (fun _ ht => Or.inl (div_pos (ball_pos _) (F.volume_positive ht)).ne')
    apply ((hc'.div U.cont (fun _ _ => (U.pos _).ne')).comp U.inverse_cont U.maps).congr
    exact fun _ ht => (eq_div_iff (U.pos _).ne').mpr (F.dilation_eq U ht)
  let q (t : ℝ) := WindowEstimate.rate n p (dilation (H t))
  have hq : ContinuousOn q D := hc.rpow_const (fun _ ht => Or.inl (dilation_pos (hv _ ht)).ne')
  have hqp (t) (ht : t ∈ D) : 0 < q t := Real.rpow_pos_of_pos (dilation_pos (hv _ ht)) _
  refine ⟨δ,hδ,?_⟩
  intro u hu
  obtain ⟨w,hw,rfl⟩ := (show u ∈ r '' D by rw [U.range]; exact hu)
  have he : ∃ t ∈ D, ∃ v ∈ Ico 0 δ, (v = δ/2 ∨ t = 0) ∧ t ≤ w ∧
      clock n p (dilation (H t)) t v = w := by
    rcases le_or_gt (q 0 * (δ/2)) w with h|h
    · obtain ⟨t,ht,hle,he⟩ := covers hD hq hqp (half_pos hδ) hw h
      exact ⟨t,ht,δ/2,⟨(half_pos hδ).le,half_lt_self hδ⟩,Or.inl rfl,hle,he⟩
    · have h₁ := hqp 0 hD.initial
      have hw₀ := (hD.slab hw).1
      refine ⟨0,hD.initial,w/q 0,⟨div_nonneg hw₀ h₁.le,?_⟩,Or.inr rfl,hw₀,?_⟩
      · apply lt_trans _ (half_lt_self hδ)
        exact (div_lt_iff₀ h₁).mpr (by rwa [mul_comm])
      · change 0+q 0 * (w/q 0) = w
        rw [zero_add,mul_div_cancel₀ _ h₁.ne']
  obtain ⟨t,ht,v,hv',hor,hle,he⟩ := he
  refine ⟨t,ht,v,hv',hor,hi t ht,fun x => ?_⟩
  apply le_trans _ (compare_density hD hf hp ch hv ht hw hle he x)
  change _ ≤ dilation (stretched a r (supp z) w)^n * (a (r w)^n * dens n z (r w) x)
  rw [← mul_assoc,← mul_pow,F.dilation_eq U hw]

end Started
end UnifiedFlow
