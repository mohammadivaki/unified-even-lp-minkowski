module

public import UnifiedFlow.FiniteMotion
public import UnifiedFlow.Lemma7

@[expose] public section
noncomputable section
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

open RadiiFlow
namespace UnifiedFlow
open RadiiFlow.Parabolic
variable {n : ℕ} {p a b t T : ℝ} {D : Set ℝ} {φ : Ambient n → ℝ}
    {z : ℝ → Spherical.Space n}
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 180000

namespace FiniteClock
open Lower

/-- Lemma 6 on a bounded half-open interval. Apply the closed-interval
estimate on an initial slab. On all subsequent slabs retain the bound for
the reciprocal test function, using the same initial value and time bound. -/
theorem upper_curvature {f : Profile n} {L : ℝ} (hn : 0 < n)
    (hw : Motion.Window D) (hL : 0 < L) (hl : ∀ t ∈ D, t ≤ L)
    (hf : ExpandsOn n p f D (supp z) (dens n z))
    (cp : Continuous f) (hp : ∀ u, 0 < f u)
    (hc : ContinuousOn z D) (hd : ∀ t ∈ D, 0 < t → DifferentiableOn ℝ z (Ioo 0 t))
    (ha : 0 < a) (hh : ∀ t ∈ D, ∀ u, supp z t u ∈ Icc a b) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ D, ∀ u, (dens n z t u)⁻¹ ≤ C := by
  let _ : Nonempty (Sphere n) := directions_nonempty _
  obtain ⟨s,hs,hs₀,hs'⟩ := hw.later 0 hw.start
  obtain ⟨K,hK,hk⟩ := lemma_6 hn hs₀ (hf.restrict hs') cp hp (hc.mono hs')
    (hd s hs hs₀) ha (fun t ht => hh t (hs' ht))
  have hr := hh 0 hw.start (Classical.arbitrary _)
  have hab := hr.1.trans hr.2
  have hb := ha.trans_le hab
  obtain ⟨q,Q,hq,hQ,hwgt⟩ := Estimates.weight_bounds (2-p) ha hab cp hp
  let M := 2*b/(q*K⁻¹)
  have hM : 0 < M := by unfold M; positivity
  have hm (v) : J p b f z (0,v) ≤ M := by
    have hu := (hwgt v _ (hh 0 hw.start v)).1
    have hv := (hf 0 hw.start).1.pos le_rfl v
    have hs' := (inv_le_comm₀ hK hv).mpr (hk 0 (left_mem_Icc.mpr hs₀.le) v)
    exact div_le_div₀ (by positivity : 0 ≤ 2*b)
      (sub_le_self _ (ha.le.trans (hh 0 hw.start v).1)) (mul_pos hq (inv_pos.mpr hK))
      (mul_le_mul hu hs' (inv_pos.mpr hK).le (hq.le.trans hu))
  have hN : 0 ≤ loss n p a b := by unfold loss; positivity
  let P := loss n p a b * L + M
  have hP : 0 < P := by unfold P; positivity
  refine ⟨max K (P*Q/b),lt_max_of_lt_left hK,fun t ht u => ?_⟩
  rcases le_or_gt t s with h|h
  · exact (hk _ ⟨hw.nonneg _ ht,h⟩ u).trans (le_max_left _ _)
  have ht₀ := hs₀.trans h
  have hi := hw.slab ht
  obtain ⟨B,_,⟨v,hv⟩,hj⟩ := reciprocal hn ht₀ (hf.restrict hi) cp hp (hc.mono hi)
    (hd t ht ht₀) ha (fun τ hτ => hh τ (hi hτ))
  have hj' : J p b f z (t,u) ≤ P := (hj _ (right_mem_Icc.mpr ht₀.le) u).trans
    (add_le_add (mul_le_mul_of_nonneg_left (hl t ht) hN) (hv.trans_le (hm v)))
  have he := (div_le_iff₀ (positive hf ht hp u)).mp hj'
  have hu := (hh t ht u).2
  have hz := (hf t ht).1.pos le_rfl u
  have hq' := (hwgt u _ (hh t ht u)).2
  have h₂ : b ≤ P*Q*dens n z t u := by
    refine (show b ≤ 2*b-supp z t u by linarith).trans (he.trans ?_)
    unfold Lower.F RadiiFlow.speed
    rw [mul_assoc P Q]
    gcongr
  apply le_max_of_le_right
  rw [inv_eq_one_div,div_le_div_iff₀ hz hb,one_mul]
  exact h₂

/-- Lemmas 6 and 7 for the same expanding solution. The second estimate of
Lemma 7 uses the initial support and is valid also at time zero. -/
theorem density_bounds (hn : 0 < n) (hφ : Newton.Smooth φ)
    (hφ₀ : ∀ u : Sphere n, 0 < φ u.val) (hw : Motion.Window D)
    (hl : ∃ L > 0, ∀ t ∈ D, t ≤ L)
    (hf : ExpandsOn n p (restrictSphere φ) D (supp z) (dens n z))
    (hc : ContinuousOn z D) (hd : ∀ t ∈ D, 0 < t → DifferentiableOn ℝ z (Ioo 0 t))
    (hs : ∀ t ∈ D, 0 < t → Local.SmoothOn t (supp z))
    (ha : 0 < a) (hb : 0 < b) (hh : ∀ t ∈ D, ∀ u, supp z t u ∈ Icc a b) :
    ∃ c d : ℝ, 0 < c ∧ ∀ t ∈ D, ∀ u, dens n z t u ∈ Icc c d := by
  obtain ⟨L,hL,h⟩ := hl
  obtain ⟨M,hM,hm⟩ := upper_curvature hn hw hL h hf hφ.cont hφ₀ hc hd ha hh
  obtain ⟨_,_,_,_,he⟩ := Polar.lemma_7 hn p hφ hφ₀ ha hb
  obtain ⟨m,hp,hm'⟩ := he (supp z 0)
  refine ⟨M⁻¹,m⁻¹,inv_pos.mpr hM,fun t ht u => ?_⟩
  have hz := (hf t ht).1.pos le_rfl u
  exact ⟨(inv_le_comm₀ hM hz).mpr (hm t ht u),(le_inv_comm₀ hp hz).mp
    (hm' hw hf hs rfl t ht (fun τ hτ => hh τ (hw.slab ht hτ)) u).1⟩

end FiniteClock

open FiniteClock

/-- On every finite interval the normalized support bounds imply two-sided
bounds on the product of the principal radii. Return from physical time by
dividing the density by the nth power of the dilation. -/
theorem finite_density (hn : 0 < n) (hφ : Newton.Smooth φ)
    (hφ₀ : ∀ u : Sphere n, 0 < φ u.val) (hT : 0 < T)
    (F : ∀ b ∈ Ioo 0 T, Slab n p φ b z) {a b : ℝ} (ha : 0 < a)
    (hh : ∀ t ∈ Ico 0 T, ∀ u, supp z t u ∈ Icc a b) :
    ∃ A d : ℝ, 0 < A ∧ ∀ t ∈ Ico 0 T, ∀ u, dens n z t u ∈ Icc A d := by
  let _ : Nonempty (Sphere n) := directions_nonempty _
  have h₀ : (0:ℝ) ∈ Ico 0 T := ⟨le_rfl,hT⟩
  have hr := hh 0 h₀ (Classical.arbitrary _)
  have hb := ha.trans_le (hr.1.trans hr.2)
  obtain ⟨R,D,A,r,U⟩ := expander hn hφ hφ₀ hT F ha hb hh
  have hR : 0 < R := (U.pos U.window.start).trans_le (U.bound _ (U.maps U.window.start)).2
  obtain ⟨c,d,hc,hd⟩ := density_bounds hn hφ hφ₀ U.window U.bounded (U.expands F)
    (U.state_cont F) (fun _ => U.state_diff hφ F) (fun _ => U.smooth hφ F)
    ha (mul_pos hR hb) (fun _ => U.size ha hh)
  refine ⟨c/R^n,d,div_pos hc (pow_pos hR n),fun s hs u => ?_⟩
  obtain ⟨t,ht,rfl⟩ := show s ∈ r '' D by rwa [U.range]
  have h := hd t ht u
  rw [FiniteClock.density,stretched] at h
  have hz := ((Trajectory.finite F).eqn _ hs).1.pos le_rfl u
  obtain ⟨h₁,h₂⟩ := U.bound _ hs
  constructor
  · rw [div_le_iff₀ (pow_pos hR n),mul_comm]
    exact h.1.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (U.pos ht).le h₂ n) hz.le)
  · exact (le_mul_of_one_le_left hz.le (one_le_pow₀ h₁)).trans h.2

end UnifiedFlow
