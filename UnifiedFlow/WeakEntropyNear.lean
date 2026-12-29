module

public import UnifiedFlow.WeakEntropy

@[expose] public section
noncomputable section
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open Set Filter Topology MeasureTheory
open RadiiFlow RadiiFlow.Parabolic RadiiFlow.Entropy
namespace UnifiedFlow.WeakEntropy
variable {n : ℕ} {p a b : ℝ} {φ : Profile n} {z : ℝ → Spherical.Space n}
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 180000

section

variable {V L : ℝ → ℝ} {d v : ℝ}

/-- The limit along a cofinal sequence determines the limit of the
increasing volume and bounds it from above. -/
theorem cofinal_limit (hm : MonotoneOn V (Ici 0)) {s : ℕ → ℝ}
    (hs : ∀ i, 0 < s i) (hs' : Tendsto s atTop atTop)
    (hv : Tendsto (V ∘ s) atTop (𝓝 v)) :
    (∀ x, 0 ≤ x → V x ≤ v) ∧ Tendsto V atTop (𝓝 v) := by
  have hb (x) (hx : 0 ≤ x) : V x ≤ v :=
    ge_of_tendsto hv ((hs'.eventually (eventually_ge_atTop x)).mono
      (fun i hi => hm hx (hs i).le hi))
  refine ⟨hb,tendsto_order.2 ⟨fun a ha => ?_,fun b hb' => ?_⟩⟩
  · obtain ⟨i,hi⟩ := (hv.eventually (lt_mem_nhds ha)).exists
    filter_upwards [eventually_ge_atTop (s i)] with t ht
    exact hi.trans_le (hm (hs i).le ((hs i).le.trans ht) ht)
  · filter_upwards [eventually_ge_atTop 0] with t ht
    exact (hb t ht).trans_lt hb'

/-- The rise in volume on [x,x+δ] is at most v−V(x). Choosing δ at
least the square root of this quantity controls the derivative at a time
in the interior, even if the remaining rise is zero. -/
theorem small_derivative (hc : ContinuousOn V (Ici 0))
    (h : ∀ t, 0 < t → HasDerivAt V (d * L t) t)
    (hb : ∀ x, 0 ≤ x → V x ≤ v)
    {x δ : ℝ} (hx : 0 ≤ x) (hδ : 0 < δ) (h' : Real.sqrt (v - V x) ≤ δ) :
    ∃ t ∈ Ioo x (x+δ), d * L t ≤ δ := by
  obtain ⟨t,ht,he⟩ := exists_deriv_eq_slope V (lt_add_of_pos_right x hδ)
    (hc.mono (fun _ hx' => hx.trans hx'.1))
    (fun u hu => (h u (hx.trans_lt hu.1)).differentiableAt.differentiableWithinAt)
  rw [(h t (hx.trans_lt ht.1)).deriv,add_sub_cancel_left] at he
  refine ⟨t,ht,he.trans_le ((div_le_iff₀ hδ).mpr ?_)⟩
  have hu := pow_le_pow_left₀ (Real.sqrt_nonneg _) h' 2
  rw [Real.sq_sqrt (sub_nonneg.mpr (hb _ hx)),sq] at hu
  exact (sub_le_sub_right (hb _ (add_nonneg hx hδ.le)) _).trans hu

theorem near_times (hd : 0 < d) (hc : ContinuousOn V (Ici 0))
    (hl : ∀ t, 0 < t → 0 ≤ L t)
    (h : ∀ t, 0 < t → HasDerivAt V (d * L t) t) {s : ℕ → ℝ}
    (hs : ∀ i, 0 < s i) (hs' : Tendsto s atTop atTop)
    (hv : Tendsto (V ∘ s) atTop (𝓝 v))
    (w : ℕ → ℝ) (hw : Tendsto w atTop atTop) :
    ∃ t : ℕ → ℝ, (∀ i, 0 < t i) ∧ Tendsto t atTop atTop ∧
      (∀ᶠ i in atTop, w i ≤ t i) ∧ Tendsto (fun i => t i - w i) atTop (𝓝 0) ∧
      Tendsto (V ∘ t) atTop (𝓝 v) ∧ Tendsto (L ∘ t) atTop (𝓝 0) := by
  have hm : MonotoneOn V (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _) hc
    · rw [interior_Ici]
      exact fun _ ht => (h _ ht).differentiableAt.differentiableWithinAt
    rw [interior_Ici]
    intro t ht
    rw [(h t ht).deriv]
    exact mul_nonneg hd.le (hl t ht)
  obtain ⟨hb,hv'⟩ := cofinal_limit hm hs hs' hv
  let x := fun i => max 0 (w i)
  have hx (i) : 0 ≤ x i := le_max_left _ _
  have hx' : Tendsto x atTop atTop := tendsto_atTop_mono (fun i => le_max_right _ _) hw
  let δ := fun i => Real.sqrt (v - V (x i)) + 1 / ((i:ℝ)+1)
  have hδ (i) : 0 < δ i := by unfold δ; positivity
  have hδ' : Tendsto δ atTop (𝓝 0) := by
    have hg := ((hv'.comp hx').const_sub v).sqrt.add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa only [sub_self,Real.sqrt_zero,zero_add,Function.comp_def] using hg
  choose t ht ht' using fun i => small_derivative hc h hb (hx i) (hδ i)
    (le_add_of_nonneg_right (by positivity : 0 ≤ 1 / ((i:ℝ)+1)))
  have ht₀ (i) := (hx i).trans_lt (ht i).1
  have hwt (i) : w i ≤ t i := (le_max_right _ _).trans (ht i).1.le
  have ht₁ := tendsto_atTop_mono hwt hw
  refine ⟨t,ht₀,ht₁,Eventually.of_forall hwt,?_,hv'.comp ht₁,?_⟩
  · refine squeeze_zero' (Eventually.of_forall fun i => sub_nonneg.mpr (hwt i)) ?_ hδ'
    filter_upwards [hw.eventually (eventually_ge_atTop 0)] with i hi
    have hti := (ht i).2.le
    rw [show x i = w i from max_eq_right hi] at hti
    exact sub_le_iff_le_add'.mpr hti
  · have hh : Tendsto (fun i => δ i / d) atTop (𝓝 0) := by
      simpa only [zero_div] using hδ'.div_const d
    exact squeeze_zero (fun i => hl _ (ht₀ i)) (fun i =>
      (le_div_iff₀ hd).mpr (by rw [mul_comm]; exact ht' i)) hh

end

/-- The multiplier is chosen once. Given any sequence of late times, a
forward displacement tending to zero suffices to obtain the weak equation
against all continuous test functions. -/
theorem near_sequence (hn : 0 < n) (F : RadiiFlow.Orbit.Evolution hn p φ z)
    {a b : ℝ} (ha : 0 < a) (hh : ∀ t, 0 ≤ t → ∀ u, supp z t u ∈ Icc a b) :
    ∃ c > (0:ℝ), ∀ w : ℕ → ℝ, Tendsto w atTop atTop →
      ∃ t : ℕ → ℝ, (∀ i, 0 < t i) ∧ Tendsto t atTop atTop ∧
      (∀ᶠ i in atTop, w i ≤ t i) ∧ Tendsto (fun i => t i - w i) atTop (𝓝 0) ∧
      ∀ f : C(Sphere n,ℝ), Tendsto (fun i =>
        (∫ u, f u * dens n z (t i) u ∂dω n) -
          ∫ u, f u * (c * supp z (t i) u ^ (p-1) / φ u) ∂dω n) atTop (𝓝 0) := by
  let _ : Nonempty (Sphere n) := directions_nonempty _
  obtain ⟨c,s,hc,_,hs,hs',hv,_⟩ := dissipation_times hn F ha hh
  refine ⟨c,hc,fun w hw => ?_⟩
  let V := fun t => mixed (dω n) (supp z t) (dens n z t)
  let L := fun t => gap (dω n) φ p (supp z t) (dens n z t)
  let A := RadiiFlow.Orbit.Model n hn
  let d := ((n:ℝ)+1)/mass (dω n) φ
  have hd : 0 < d := div_pos (by positivity) (mass_pos (dω n) F.contφ F.posφ)
  have hc' : ContinuousOn V (Ici 0) :=
    (RadiiFlow.Orbit.volume_cont A univ).comp F.cont (fun _ _ => mem_univ _)
  have hl (t) (ht : 0 < t) : 0 ≤ L t := gap_nonneg F.contφ F.posφ (A.S (z t)).continuous
    (fun u => ha.trans_le (hh t ht.le u).1) (RadiiFlow.Orbit.density_cont A (z t)) p
  have h (t) (ht : 0 < t) : HasDerivAt V (d * L t) t := by
    have H : HasDerivAt (fun s => -V s) (-(((n:ℝ)+1) * L t / mass (dω n) φ)) t :=
      F.derivative t ht
    simpa only [Pi.neg_def,neg_neg,d,div_mul_eq_mul_div] using H.neg
  obtain ⟨t,ht,ht',htw,hdiff,h₁,h₂⟩ := near_times hd hc' hl h hs hs' hv w hw
  exact ⟨t,ht,ht',htw,hdiff,tendsto_tests F ha hh ht h₁ h₂⟩

end UnifiedFlow.WeakEntropy
