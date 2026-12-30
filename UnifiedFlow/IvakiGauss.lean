module

public import RadiiFlow.EstimatesStandaloneFlow

/-!
# The upper Gauss curvature bound in §4.2

In Lemma 9.2 of Ivaki (2016) the ambient dimension is n+1 in our notation.
Write R = |X|², V = φ h^(2-p)/K and β = n+2-p. The test
R^(β/2) - λV touches zero when log V - (β/2) log(R/2)
touches the corresponding constant from above. Both terms in the original
test have degree β. In the evolution of the logarithmic ratio the two
normalization terms cancel.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open RadiiFlow RadiiFlow.Estimates RadiiFlow.Parabolic

namespace UnifiedFlow.Ivaki

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000

open Finset in
/-- The logarithmic derivative of the product of the radii in the identity
direction is the trace of the inverse matrix of radii. -/
theorem inverse_trace {l : ℕ} {r : Fin (l+1) → ℝ} (hr : ∀ i, 0 < r i) :
    linearRatio (l+1) r 1 = ∑ i, (r i)⁻¹ := by
  rw [linearRatio, ← Newton.coeff_sum, sum_div]
  refine sum_congr rfl fun i _ => ?_
  have h : (univ.erase i).powersetCard l = {univ.erase i} := by
    simpa [card_erase_of_mem] using powersetCard_self (univ.erase i)
  rw [Pi.one_apply, mul_one, div_eq_iff (pk_pos (le_refl _) hr).ne',
    Newton.coeff, NewtonInequality.P, h, sum_singleton, pk_top,
    ← mul_prod_erase _ r (mem_univ i), inv_mul_cancel_left₀ (hr i).ne']

open Finset in
/-- The arithmetic–geometric mean inequality for the principal curvatures,
in the form used at contact in Lemma 9.2. -/
theorem density_of_trace {l : ℕ} {r : Fin (l+1) → ℝ} {C : ℝ} (hr : ∀ i, 0 < r i)
    (hC : 0 < C) (htrace : linearRatio (l+1) r 1 ≤ C) :
    (C/((l+1:ℕ):ℝ))⁻¹ ^ (l+1) ≤ sigma (l+1) r := by
  rw [inverse_trace hr] at htrace
  have hn : (0:ℝ) < ((l+1:ℕ):ℝ) := by positivity
  have hgm := Real.geom_mean_le_arith_mean univ (fun _ => 1) (fun i => (r i)⁻¹)
    (fun _ _ => zero_le_one) (by simpa using hn) (fun i _ => (inv_pos.mpr (hr i)).le)
  simp only [Real.rpow_one, one_mul, sum_const, nsmul_eq_mul, mul_one, card_univ,
    Fintype.card_fin] at hgm
  have hp := prod_pos (s := univ) (fun i _ => inv_pos.mpr (hr i))
  have h := pow_le_pow_left₀ (Real.rpow_nonneg hp.le _)
    (hgm.trans (div_le_div_of_nonneg_right htrace hn.le)) (l+1)
  rw [Real.rpow_inv_natCast_pow hp.le (Nat.succ_ne_zero _), prod_inv_distrib] at h
  rw [sigma, pk_top, Nat.choose_self, Nat.cast_one, div_one, inv_pow]
  exact (inv_le_comm₀ (pow_pos (div_pos hC hn) _) (prod_pos (fun i _ => hr i))).mpr h

def ivakiTest {X : Type*} (p k : ℝ) (V R : ℝ × X → ℝ) (q : ℝ × X) :=
  Real.log (V q) - ((2+k-p)/2)*Real.log (R q/2)

set_option maxHeartbeats 800000 in
/-- The spatial minimum of the logarithmic test function in Ivaki, Lemma 9.2. -/
theorem first_contact {X : Type*} {n l : ℕ} {p t h η G : ℝ} {x : X} {r : Fin n → ℝ}
    {V R : ℝ × X → ℝ} {c : Fin n → ℝ → X} {u g U W : Fin n → ℝ}
    (hk : l+1 ≤ n) (hr : ∀ i, 0 < r i) (hh : 0 < h) (hp : p ≤ ((l+1:ℕ):ℝ) + 1)
    (hq : 0 < V (t,x)) (hρ : 0 < R (t,x)) (hg : ∀ i, (g i)^2 ≤ R (t,x))
    (hV : DirectionsAt c x (fun y => V (t,y)) u U)
    (hR : DirectionsAt c x (fun y => R (t,y)/2) (fun i => r i*g i) W)
    (hm : MinAt (ivakiTest p (l+1:ℕ) V R) t x)
    (hdV : Dt V t x
      (V (t,x)*linearRatio (l+1) r U + (2-p)*V (t,x)^2/h +
        V (t,x)^2*linearRatio (l+1) r 1 - (2+((l+1:ℕ):ℝ)-p)*η*V (t,x)))
    (hdR : HasDerivWithinAt (fun s => R (s,x)/2)
      (V (t,x)*linearRatio (l+1) r W +
        (((l+1:ℕ):ℝ)+1)*h*V (t,x) - η*R (t,x) + V (t,x)*G -
        V (t,x)*linearRatio (l+1) r (fun i => (r i)^2)) (Iio t) t) :
    ∃ d, Dt (ivakiTest p (l+1:ℕ) V R) t x d ∧
      V (t,x)*((2-p)/h + linearRatio (l+1) r 1 -
        ((2+((l+1:ℕ):ℝ)-p)/R (t,x))*((((l+1:ℕ):ℝ)+1)*h+G)) ≤ d := by
  let β := 2+((l+1:ℕ):ℝ)-p
  have hβ : 1 ≤ β := by unfold β; linarith only [hp]
  have hβ₀ : 0 < β := zero_lt_one.trans_le hβ
  have hR₂ : 0 < R (t,x)/2 := half_pos hρ
  have hc (y) : 1*Real.log (V (t,x)) - (β/2)*Real.log (R (t,x)/2) ≤
      1*Real.log (V (t,y)) - (β/2)*Real.log (R (t,y)/2) := by
    simpa only [one_mul,ivakiTest,β] using hm y
  have hi := (hV.log hq).contact (hR.log hR₂) hc
  have hw : (β*V (t,x)/R (t,x)) • (W - fun i => (r i)^2) ≤ U := by
    intro i
    obtain ⟨he,h₂⟩ := hi i
    rw [one_mul] at he h₂
    rw [he] at h₂
    have h₃ : β/R (t,x)*(W i - (r i)^2) ≤ U i/V (t,x) := by
      apply le_trans _ (le_sub_iff_add_le.mp h₂)
      have hs := mul_nonneg (sq_nonneg (r i))
        (add_nonneg (mul_nonneg (sub_nonneg.mpr hβ) (sq_nonneg (g i)))
          (sub_nonneg.mpr (hg i)))
      field_simp
      linarith only [hs]
    change β*V (t,x)/R (t,x)*(W i - (r i)^2) ≤ U i
    convert (le_div_iff₀ hq).mp h₃ using 1
    ring
  have hl := linearRatio_mono hk hr hw
  have hsub : linearRatio (l+1) r (W - fun i => (r i)^2) =
      linearRatio (l+1) r W - linearRatio (l+1) r (fun i => (r i)^2) := by
    rw [linearRatio,linearRatio,linearRatio,map_sub,sub_div]
  rw [linearRatio_mul,hsub] at hl
  unfold Dt at hdV
  have hd := (hdV.log hq.ne').sub ((hdR.log hR₂.ne').const_mul (β/2))
  refine ⟨_,hd,?_⟩
  apply le_trans (le_add_of_nonneg_left (sub_nonneg.mpr hl))
  apply le_of_eq
  unfold β
  field_simp
  ring

private theorem positive_reaction {p k S a b h D E F : ℝ} (hk : 0 < k)
    (hp : p ≤ k+1) (ha : 0 < a) (hh : h ∈ Icc a b) (hs : a^2 ≤ S)
    (he : 0 ≤ E) (hd : D ≤ E)
    (hF : 1 + |2-p|/a + (2+k-p)/a^2*((k+1)*b+E) < F) :
    0 ≤ (2-p)/h + F - (2+k-p)/S*((k+1)*h+D) := by
  have hh' := ha.trans_le hh.1
  have hb := hh'.trans_le hh.2
  have hβ : 0 < 2+k-p := by linarith
  have hs' := (pow_pos ha 2).trans_le hs
  have hu : -(|2-p|/a) ≤ (2-p)/h := by
    refine le_trans (neg_le_neg (div_le_div_of_nonneg_left (abs_nonneg _) ha hh.1)) ?_
    rw [← neg_div]
    exact div_le_div_of_nonneg_right (neg_abs_le _) hh'.le
  have hw : (2+k-p)/S*((k+1)*h+D) ≤ (2+k-p)/a^2*((k+1)*b+E) := by
    exact (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hh.2
      (by positivity : 0 ≤ k+1)) hd) (div_pos hβ hs').le).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hβ.le (by positivity) hs) (by positivity))
  linarith only [hu,hw,hF]

private theorem barrier_of_log {V R β I : ℝ} (hv : 0 < V) (hr : 0 < R)
    (h : I ≤ Real.log V - β * Real.log (R/2)) :
    R ^ β < Real.exp (1 - I + β * Real.log 2) * V := by
  rw [← Real.log_lt_log_iff (Real.rpow_pos_of_pos hr _) (by positivity),
    Real.log_rpow hr, Real.log_mul (Real.exp_pos _).ne' hv.ne', Real.log_exp]
  rw [Real.log_div hr.ne' (by norm_num)] at h
  linarith only [h]

open RadiiFlow.Estimates.Spatial

variable {l : ℕ} {a b p M : ℝ} {D : Set ℝ}

/-- Lemma 9.2 of Ivaki (2016) along the flow in §4.2.
Here β = n+2-p ≥ 1 and n = l+1. The constant λ works on every time slab. -/
theorem lemma_9_2_barrier {z : ℝ → Spherical.Space (l+1)} {φ : Profile (l+1)}
    (hp : p ≤ ((l+1:ℕ):ℝ)+1) (hφ : Continuous φ) (hφ₀ : ∀ x, 0 < φ x)
    (hφ₁ : LogGradient φ M) (hD : Convex ℝ D) (h₀ : 0 ∈ D)
    (hi : ∀ s ∈ D, 0 < s → s ∈ interior D)
    (hc : ContinuousOn z D) (hd : DifferentiableOn ℝ z (interior D))
    (hf : NormalizedOn (l+1) p φ D (supp z) (dens (l+1) z))
    (ha : 0 < a) (hh : ∀ t ∈ D, 0 ≤ t → ∀ u, supp z t u ∈ Icc a b) :
    ∃ Λ : ℝ, 0 < Λ ∧ ∀ t ∈ D, 0 ≤ t → ∀ u,
      distanceSq z (t,u) ^ ((2+((l+1:ℕ):ℝ)-p)/2) <
        Λ * speedOn p φ (supp z) (dens (l+1) z) (t,u) := by
  let _ : Nonempty (Sphere (l+1)) := directions_nonempty _
  obtain ⟨v⟩ := directions_nonempty (l+1)
  have hab := (hh _ h₀ le_rfl v).1.trans (hh _ h₀ le_rfl v).2
  have hb := ha.trans_le hab
  let k := ((l+1:ℕ):ℝ)
  let β := 2+k-p
  have hk : 0 < k := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hβ : 0 < β := by unfold β k; linarith
  let C := driftBound (l+1) p a b M
  have hC : 0 ≤ C := driftBound_nonneg _ _ _ ha hb
  let A := 1 + |2-p|/a + β/a^2*((k+1)*b+C)
  have hA : 0 < A := by unfold A; positivity
  have hs : Entropy.SmoothPath D (supp z) := ⟨z,hc,hd,fun _ _ => rfl⟩
  have HE := Entropy.flow_of_normalized (Nat.succ_pos l) le_rfl hφ hφ₀ hs hf
  have hR := distance_continuous hc HE.posh
  obtain ⟨B,hB⟩ := supports_on hf
  have hr (t) (ht : t ∈ D) (ht₀ : 0 ≤ t) (u : Directions (l+1)) :=
    distance_bounds (hB t ht).2.1 (hB t ht).1 ha (hh t ht ht₀) u
  let V := speedOn p φ (supp z) (dens (l+1) z)
  have hv : ContinuousOn V (D ×ˢ univ) :=
    ((hφ.comp continuous_snd).continuousOn.mul (HE.conth.rpow_const
      (fun x hx => Or.inl (HE.posh _ hx.1 x.2).ne'))).mul HE.contσ
  have hv₀ (x) (hx : x ∈ D ×ˢ (univ : Set (Directions (l+1)))) : 0 < V x :=
    mul_pos (mul_pos (hφ₀ _) (Real.rpow_pos_of_pos (HE.posh _ hx.1 x.2) _))
      ((hf _ hx.1).1.pos le_rfl _)
  let χ := ivakiTest p k V (distanceSq z)
  have hχ : ContinuousOn χ (D ×ˢ univ) := by
    refine (hv.log (fun x hx => (hv₀ x hx).ne')).sub
      (continuousOn_const.mul ((hR.div_const 2).log ?_))
    intro x hx
    have hhx := HE.posh _ hx.1 x.2
    unfold distanceSq
    exact ne_of_gt (by positivity)
  have hχ₀ : Continuous (fun u => χ (0,u)) :=
    hχ.comp_continuous (continuous_const.prodMk continuous_id) (fun u => ⟨h₀,mem_univ _⟩)
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMinOn univ_nonempty hχ₀.continuousOn
  obtain ⟨q,_,hq,_,hw⟩ := weight_bounds (2-p) ha hab hφ hφ₀
  let J := Real.log (q * ((A/k)⁻¹)^(l+1)) - β/2 * Real.log (b^2/2)
  let I := min (χ (0,x)) J
  refine ⟨Real.exp (1-I+β/2*Real.log 2), Real.exp_pos _, ?_⟩
  intro T hdt hT₀ y
  have hI := hD.ordConnected.out h₀ hdt
  refine barrier_of_log (hv₀ _ ⟨hdt,mem_univ _⟩) ((pow_pos ha 2).trans_le (hr T hdt hT₀ y).1) ?_
  change I ≤ χ (T,y)
  suffices hhχ : ∀ z' ∈ slab (Sphere (l+1)) T, I ≤ χ z' from
    hhχ (T,y) ⟨⟨hT₀,le_rfl⟩,mem_univ _⟩
  apply lower_barrier (hχ.mono (prod_mono_left hI))
    (fun u => (min_le_left _ _).trans (hx (mem_univ u)))
  intro t ht u hu hsml
  have hdt := hI (show t ∈ Icc 0 T from ⟨ht.1.le,ht.2⟩)
  have ht' := hi t hdt ht.1
  obtain ⟨hs',hb',hσ⟩ := hB t hdt
  let e := Spherical.Newton.basis (B t) u
  choose L hL hL' using fun i => hφ₁ u (axis u e i) (perp u e i)
  have hG := drift_bound (u:=u) p hb' hs' ha (hh t hdt ht.1.le) hL'
  have hz := (hd.differentiableAt (isOpen_interior.mem_nhds ht')).hasDerivAt
  have hpos := HE.posh t hdt
  have hρ := hr t hdt ht.1.le u
  have hρ₀ := (pow_pos ha 2).trans_le hρ.1
  have hvt : 0 < V (t,u) := hv₀ _ ⟨hdt,mem_univ _⟩
  have hg (i : Fin (l+1)) : (component (B t).s u e i)^2 ≤ distanceSq z (t,u) := by
    rw [distance_eq e hb' (hpos u)]
    exact (Finset.single_le_sum (f:=fun i => (component (B t).s u e i)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans (le_add_of_nonneg_left (sq_nonneg _))
  have hpr := principal_basis u (B t)
  obtain ⟨_,hV⟩ := speed_jet u (B t) hz hf ht'
  obtain ⟨d,hder,hlo⟩ := first_contact le_rfl (hs' u) (hpos u) hp hvt hρ₀ hg hV
    (full_distance_jet u (B t) e hb' hpos hpr) hu
    (speed_time u (B t) le_rfl hb' hs' hσ hz hf ht')
    (full_distance_time u (B t) e le_rfl hφ₀ hb' hs' hpr hσ hL hz hf ht')
  refine ⟨d,hder,le_trans (mul_nonneg hvt.le ?_) hlo⟩
  apply positive_reaction hk hp ha (hh t hdt ht.1.le u) hρ.1 hC hG
  by_contra! htrace
  have hl : ((A/k)⁻¹)^(l+1) ≤ dens (l+1) z t u :=
    (density_of_trace (hs' u) hA htrace).trans_eq (hσ u)
  have hv' : q * ((A/k)⁻¹)^(l+1) ≤ V (t,u) :=
    mul_le_mul (hw _ _ (hh t hdt ht.1.le u)).1 hl (by positivity)
      (hq.le.trans (hw _ _ (hh t hdt ht.1.le u)).1)
  apply (hsml.trans_le (min_le_right _ _)).not_ge
  exact sub_le_sub (Real.log_le_log (by positivity) hv')
    (mul_le_mul_of_nonneg_left (Real.log_le_log (half_pos hρ₀)
      (div_le_div_of_nonneg_right hρ.2 (by norm_num))) (half_pos hβ).le)

/-- The upper Gauss curvature bound at the beginning of §4.2, expressed as
a positive lower bound for the curvature function. -/
theorem lemma_9_2 {n : ℕ} {z : ℝ → Spherical.Space n} {φ : Ambient n → ℝ}
    (hn : 0 < n) (hp : p ≤ (n:ℝ)+1)
    (hφ : Newton.Smooth φ) (hφ₀ : ∀ u : Sphere n, 0 < φ u.val)
    (hD : Convex ℝ D) (h₀ : 0 ∈ D) (hi : ∀ s ∈ D, 0 < s → s ∈ interior D)
    (hc : ContinuousOn z D) (hd : DifferentiableOn ℝ z (interior D))
    (hf : NormalizedOn n p (fun u => φ u.val) D (supp z) (dens n z))
    (ha : 0 < a) (hh : ∀ t ∈ D, 0 ≤ t → ∀ u, supp z t u ∈ Icc a b) :
    ∃ c : ℝ, 0 < c ∧ ∀ t ∈ D, 0 ≤ t → ∀ u, c ≤ dens n z t u := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨f,hf₁⟩ := datum_lift hφ
  have hfpos (u) : 0 < Spherical.Space.S (l+1) f u := by rw [hf₁]; exact hφ₀ u
  obtain ⟨M,hM⟩ := gradient_bounded hfpos
  have hl := gradient_to_log hfpos hM
  rw [hf₁] at hl
  obtain ⟨Λ,hΛ,hχ⟩ := lemma_9_2_barrier hp hφ.cont hφ₀ hl hD h₀ hi hc hd hf ha hh
  obtain ⟨v⟩ := directions_nonempty (l+1)
  have hab := (hh _ h₀ le_rfl v).1.trans (hh _ h₀ le_rfl v).2
  obtain ⟨_,Q,_,hQ,hw⟩ := weight_bounds (2-p) ha hab hφ.cont hφ₀
  let e := (2+((l+1:ℕ):ℝ)-p)/2
  have he : 0 ≤ e := by unfold e; linarith
  have hr := Real.rpow_pos_of_pos (pow_pos ha 2) e
  obtain ⟨B,hB⟩ := supports_on hf
  refine ⟨(a^2)^e / Λ / Q, div_pos (div_pos hr hΛ) hQ, ?_⟩
  intro t ht ht₀ u
  have hh' := hh t ht ht₀
  apply density_lower (div_pos hr hΛ) (mul_pos (hφ₀ u) (Real.rpow_pos_of_pos
    (ha.trans_le (hh' u).1) (2-p))) (hw _ _ (hh' u)).2
    (V := speedOn p (fun u => φ u.val) (supp z) (dens (l+1) z) (t,u)) _ rfl
  have hs := (distance_bounds (hB t ht).2.1 (hB t ht).1 ha hh' u).1
  apply (div_le_iff₀ hΛ).mpr
  rw [mul_comm]
  exact (Real.rpow_le_rpow (sq_nonneg _) hs he).trans (hχ t ht ht₀ u).le

end UnifiedFlow.Ivaki
