module

public import RadiiFlow.Parabolic
public import RadiiFlow.EntropyComparison

@[expose] public section
noncomputable section
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open Set Filter Topology MeasureTheory
open RadiiFlow RadiiFlow.Parabolic RadiiFlow.Entropy
namespace UnifiedFlow.WeakEntropy
variable {n : ℕ} {p a b : ℝ} {φ : Profile n} {z : ℝ → Spherical.Space n}
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 180000

/-- Choose a time between each pair of successive integer times by the
mean value theorem. The increments of a bounded increasing function tend
to zero. -/
theorem times {V L : ℝ → ℝ} {d B : ℝ} (hd : 0 < d)
    (hc : ContinuousOn V (Ici 0)) (hp : 0 < V 0)
    (hb : ∀ t, 0 ≤ t → V t ≤ B) (hl : ∀ t, 0 < t → 0 ≤ L t)
    (h : ∀ t, 0 < t → HasDerivAt V (d * L t) t) :
    ∃ (v : ℝ) (t : ℕ → ℝ), 0 < v ∧ StrictMono t ∧ (∀ i, 0 < t i) ∧
      Tendsto t atTop atTop ∧ Tendsto (V ∘ t) atTop (𝓝 v) ∧
      Tendsto (L ∘ t) atTop (𝓝 0) := by
  have hm : MonotoneOn V (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _) hc
    · rw [interior_Ici]
      exact fun _ ht => (h _ ht).differentiableAt.differentiableWithinAt
    rw [interior_Ici]
    intro t ht
    rw [(h t ht).deriv]
    exact mul_nonneg hd.le (hl t ht)
  let W := fun i : ℕ => V i
  have hw : Monotone W := fun i j hij =>
    hm (Nat.cast_nonneg i) (Nat.cast_nonneg j) (Nat.cast_le.mpr hij)
  have hu : BddAbove (range W) := ⟨B,by rintro _ ⟨i,rfl⟩; exact hb _ (Nat.cast_nonneg i)⟩
  let v := ⨆ i, W i
  have hv : 0 < v := (show 0 < W 0 by simpa [W] using hp).trans_le (le_ciSup hu 0)
  have he (i : ℕ) : ∃ t ∈ Ioo (i:ℝ) (i+1), d * L t = W (i+1) - W i := by
    obtain ⟨t,ht,he⟩ := exists_deriv_eq_slope V (lt_add_one (i:ℝ))
      (hc.mono (fun _ hx => (Nat.cast_nonneg i).trans hx.1))
      (fun x hx => (h x ((Nat.cast_nonneg i).trans_lt hx.1)).differentiableAt.differentiableWithinAt)
    refine ⟨t,ht,?_⟩
    rw [(h t ((Nat.cast_nonneg i).trans_lt ht.1)).deriv,
      show (i:ℝ)+1-i = 1 by ring,div_one] at he
    simpa [W] using he
  choose t ht heq using he
  have ht₀ (i) := (Nat.cast_nonneg i).trans_lt (ht i).1
  have htm : StrictMono t := strictMono_nat_of_lt_succ fun i =>
    (ht i).2.trans (by simpa using (ht (i+1)).1)
  have htl : Tendsto t atTop atTop :=
    tendsto_atTop_mono (fun i => (ht i).1.le) tendsto_natCast_atTop_atTop
  have hw₁ : Tendsto W atTop (𝓝 v) := tendsto_atTop_ciSup hw hu
  have hw₂ : Tendsto (fun i => W (i+1)) atTop (𝓝 v) := hw₁.comp (tendsto_add_atTop_nat 1)
  refine ⟨v,t,hv,htm,ht₀,htl,?_,?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le hw₁ hw₂
      (fun i => hm (Nat.cast_nonneg i) (ht₀ i).le (ht i).1.le)
      (fun i => hm (ht₀ i).le (Nat.cast_nonneg (i+1))
        (by simpa using (ht i).2.le))
  · have hh : Tendsto (fun i => (W (i+1)-W i)/d) atTop (𝓝 0) := by
      simpa only [sub_self,zero_div] using (hw₂.sub hw₁).div_const d
    refine hh.congr' ?_
    filter_upwards with i
    rw [Function.comp_apply,← heq,mul_div_cancel_left₀ _ hd.ne']

/-- Extract a sequence with vanishing entropy gap from the first variation
and the two support bounds. Only smoothness on finite time intervals enters
the variation. -/
theorem dissipation_times (hn : 0 < n) (F : RadiiFlow.Orbit.Evolution hn p φ z)
    {a b : ℝ} (ha : 0 < a) (hh : ∀ t, 0 ≤ t → ∀ u, supp z t u ∈ Icc a b) :
    ∃ (c : ℝ) (t : ℕ → ℝ), 0 < c ∧ StrictMono t ∧ (∀ i, 0 < t i) ∧
      Tendsto t atTop atTop ∧
      Tendsto (fun i => mixed (dω n) (supp z (t i)) (dens n z (t i)))
        atTop (𝓝 (c * mass (dω n) φ)) ∧
      Tendsto (fun i => gap (dω n) φ p (supp z (t i)) (dens n z (t i))) atTop (𝓝 0) := by
  let _ : Nonempty (Sphere n) := directions_nonempty _
  let V := fun t => mixed (dω n) (supp z t) (dens n z t)
  let L := fun t => gap (dω n) φ p (supp z t) (dens n z t)
  let A := RadiiFlow.Orbit.Model n hn
  let d := ((n:ℝ)+1)/mass (dω n) φ
  have hm := mass_pos (dω n) F.contφ F.posφ
  have hd : 0 < d := div_pos (by positivity) hm
  have hc : ContinuousOn V (Ici 0) :=
    (RadiiFlow.Orbit.volume_cont A univ).comp F.cont (fun _ _ => mem_univ _)
  have hs (t) : Continuous (dens n z t) := RadiiFlow.Orbit.density_cont A (z t)
  have h₀ : 0 < V 0 := mixed_pos (dω n) (A.S (z 0)).continuous
    (fun u => ha.trans_le (hh 0 le_rfl u).1) (hs _) ((F.motion 0 le_rfl).1.pos le_rfl)
  have hb (t) (ht : 0 ≤ t) : V t ≤ b^(n+1)*(dω n).real univ :=
    (div_le_iff₀ (omega_pos (dω n))).mp
      (remark_2_8_1 le_rfl ⟨z t,rfl⟩ (F.motion t ht).1 ha (hh t ht)).2
  have hl (t) (ht : 0 < t) : 0 ≤ L t := gap_nonneg F.contφ F.posφ (A.S (z t)).continuous
    (fun u => ha.trans_le (hh t ht.le u).1) (hs _) p
  have hv (t) (ht : 0 < t) : HasDerivAt V (d * L t) t := by
    have H : HasDerivAt (fun s => -V s) (-(((n:ℝ)+1) * L t / mass (dω n) φ)) t :=
      F.derivative t ht
    simpa only [Pi.neg_def,neg_neg,d,div_mul_eq_mul_div] using H.neg
  obtain ⟨v,t,hv',ht,ht₀,ht',h₁,h₂⟩ := times hd hc h₀ hb hl hv
  refine ⟨v / mass (dω n) φ,t,div_pos hv' hm,ht,ht₀,ht',?_,h₂⟩
  rw [div_mul_cancel₀ _ hm.ne']
  exact h₁

end UnifiedFlow.WeakEntropy
