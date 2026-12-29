module

public import UnifiedFlow.VolumeFlow

@[expose] public section
noncomputable section
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

open RadiiFlow
namespace UnifiedFlow
open RadiiFlow.Motion RadiiFlow.Orbit Parabolic
variable {n : ℕ} {p t : ℝ} {D : Set ℝ} {φ s : Ambient n → ℝ} {Z : Surface n}
    {X : ℝ → Surface n} {ν : ℝ → Sphere n → Sphere n} {z : ℝ → Spherical.Space n}
    {a r : ℝ → ℝ} {hn : 0 < n}
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 180000

/-- The factor dτ/dt on p. 272. -/
def volumeRate (p : ℝ) (X : ℝ → Surface n) (t : ℝ) :=
  (V (Embedding.support (X t)) / ball n) ^ ((1+(n:ℝ)-p) / ((n:ℝ)+1))

/-- The time in the volume normalization. -/
def volumeTime (p : ℝ) (X : ℝ → Surface n) (t : ℝ) :=
  ∫ s in (0:ℝ)..t, volumeRate p X s

private theorem rate_dilation {h : Profile n} (hv : 0 < V h) (p : ℝ) :
    Entropy.timeRate n p (dilation h) =
      (V h / ball n) ^ ((1+(n:ℝ)-p) / ((n:ℝ)+1)) := by
  have hb := ball_pos n
  unfold Entropy.timeRate dilation
  rw [← Real.rpow_mul (by positivity),show ((n:ℝ)+1)⁻¹ * -(1+n-p) =
    -((1+n-p) / ((n:ℝ)+1)) by ring,Real.rpow_neg (by positivity),
    ← Real.inv_rpow (by positivity),inv_div]

/-- A positive continuous change of time, bounded below away from zero,
is invertible on the entire real line after extension to negative time. -/
private theorem make_clock {f : ℝ → ℝ} (hc : ContinuousOn f (Ici 0))
    {m : ℝ} (hm : 0 < m) (hl : ∀ t, 0 ≤ t → m ≤ f t) :
    ∃ b : ℝ ≃o ℝ, b 0 = 0 ∧ ∀ t, 0 ≤ t → HasDerivAt b (f t) t := by
  let g (t : ℝ) := f (max 0 t)
  have hg : Continuous g := hc.comp_continuous (continuous_const.max continuous_id)
    (fun _ => le_max_left _ _)
  obtain ⟨b,hb,hd⟩ := primitive hg
  have hbc : Continuous b := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have hge (t) : m ≤ deriv b t := by
    rw [(hd t).deriv]
    exact hl _ (le_max_left _ _)
  have hmono : StrictMono b := strictMono_of_deriv_pos (fun t => hm.trans_le (hge t))
  have hdiff : Differentiable ℝ b := fun t => (hd t).differentiableAt
  have hle (x y : ℝ) (h : x ≤ y) : m * (y-x) ≤ b y - b x :=
    (convex_univ (𝕜 := ℝ)).mul_sub_le_image_sub_of_le_deriv hbc.continuousOn
      hdiff.differentiableOn (fun s _ => hge s) x (mem_univ _) y (mem_univ _) h
  have hs : Function.Surjective b := by
    intro y
    let x := max 0 (|y| / m)
    have hx : 0 ≤ x := le_max_left _ _
    have hy : |y| ≤ m*x := (div_le_iff₀' hm).mp (le_max_right _ _)
    have hl := hle (-x) 0 (neg_nonpos.mpr hx)
    have hr := hle 0 x hx
    obtain ⟨u,_,hu⟩ := intermediate_value_Icc (neg_le_self hx) hbc.continuousOn
      (show y ∈ Icc (b (-x)) (b x) from ⟨by linarith [(abs_le.mp hy).1],
        by linarith [(abs_le.mp hy).2]⟩)
    exact ⟨u,hu⟩
  refine ⟨hmono.orderIsoOfSurjective b hs,hb,fun t ht => ?_⟩
  change HasDerivAt b (f t) t
  simpa only [g,max_eq_right ht] using hd t


/-- The uniform upper bound for the nonlocal term on p. 272 uses only
the two bounds for the support function and the lower bound for Gauss curvature. -/
theorem uniform_multiplier_bound {φ : Profile n} (hφ : Continuous φ) (p : ℝ)
    {l : ℝ} (hl : 0 < l) (R B : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ h σ : Profile n, (∀ u, h u ∈ Icc l R) →
      (∀ u, σ u ∈ Icc 0 B) → multiplier p φ h σ ≤ M := by
  obtain ⟨A,hA⟩ := isCompact_univ.exists_bound_of_continuousOn hφ.continuousOn
  have hc : ContinuousOn (fun x : ℝ => x ^ (2-p)) (Icc l R) :=
    continuousOn_id.rpow_const (fun _ hx => Or.inl (hl.trans_le hx.1).ne')
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  let d := ((n:ℝ)+1) * ball n
  let m := (A*C*B^2) * (dω n).real univ
  refine ⟨max 1 (m/d),lt_of_lt_of_le one_pos (le_max_left _ _),?_⟩
  intro h σ hh hσ
  refine le_trans ?_ (le_max_right _ _)
  apply div_le_div_of_nonneg_right _ (mul_pos (by positivity) (ball_pos _)).le
  apply le_trans (le_abs_self _)
  rw [← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le_const
  filter_upwards with u
  rw [norm_mul,norm_mul,norm_pow]
  have h₁ := hA u (mem_univ _)
  have h₂ := hC _ (hh u)
  have h₃ : ‖σ u‖ ≤ B := by rw [Real.norm_of_nonneg (hσ u).1]; exact (hσ u).2
  exact mul_le_mul (mul_le_mul h₁ h₂ (norm_nonneg _) ((norm_nonneg _).trans h₁))
    (pow_le_pow_left₀ (norm_nonneg _) h₃ 2) (by positivity)
    (mul_nonneg ((norm_nonneg _).trans h₁) ((norm_nonneg _).trans h₂))

namespace Path
variable (F : Path hn p φ s Z D X ν z a r)
include F

/-- On the orbit closure the derivative of τ in the auxiliary time
has a positive minimum. -/
theorem volume_clock :
    ∃ b : ℝ ≃o ℝ, b 0 = 0 ∧ ∀ t, 0 ≤ t →
      HasDerivAt b (Entropy.timeRate n p (dilation (supp z t))) t := by
  let A := Model n hn
  let H := F.solution.estimates.some
  let Y := closure (z '' Ici 0)
  have hc : IsCompact Y := A.compact_of_bounds H.openSet H.contains H.smooth H.bound
  have hz (t : ℝ) (ht : 0 ≤ t) : z t ∈ Y := subset_closure ⟨t,ht,rfl⟩
  let g (x : Spherical.Space n) := Entropy.timeRate n p (dilation (Spherical.Space.S n x))
  have hg : ContinuousOn g Y := (dilation_cont H).rpow_const
    (fun _ hx => Or.inl (dilation_pos (V_pos H hx)).ne')
  obtain ⟨y,hy,hmin⟩ := hc.exists_isMinOn ⟨z 0,hz _ le_rfl⟩ hg
  have hp : 0 < g y := Real.rpow_pos_of_pos (dilation_pos (V_pos H hy)) _
  exact make_clock (f := g ∘ z) (hg.comp F.solution.evolution.cont (fun _ ht => hz _ ht))
    hp (fun t ht => hmin (hz t ht))

theorem rate_eq (ht : t ∈ D) :
    volumeRate p X t = Entropy.timeRate n p (dilation (supp z (r t))) *
      (Entropy.timeRate n p (a (r t)))⁻¹ := by
  have hx : z (r t) ∈ closure (z '' Ici 0) := subset_closure ⟨_,F.time.maps ht,rfl⟩
  let H := F.solution.estimates.some
  obtain ⟨hp,hs⟩ := data H hx
  have hv := V_pos H hx
  have ha := F.time.pos (r t)
  have he : ⇑(Embedding.support (X t)) = fun u => a (r t) * supp z (r t) u := F.repr t ht
  have hv' : 0 < V (Embedding.support (X t)) := by
    rw [he,V_scale (x := z (r t)) hp hs ha]
    exact mul_pos (pow_pos ha _) hv
  have hd : dilation (Embedding.support (X t)) * a (r t) = dilation (supp z (r t)) := by
    rw [he]
    exact dilation_scale (x := z (r t)) hp hs hv ha
  rw [volumeRate,← rate_dilation hv',← hd]
  unfold Entropy.timeRate
  rw [Real.mul_rpow (dilation_pos hv').le ha.le,mul_inv_cancel_right₀]
  exact (Real.rpow_pos_of_pos ha _).ne'

theorem volumeRate_cont : ContinuousOn (volumeRate p X) D := by
  let H := F.solution.estimates.some
  have hc : ContinuousOn (fun t => dilation (supp z t)) (Ici 0) :=
    (dilation_cont H).comp F.solution.evolution.cont (fun t ht => subset_closure ⟨t,ht,rfl⟩)
  have hpos (t : ℝ) (ht : t ∈ Ici (0:ℝ)) : 0 < dilation (supp z t) :=
    dilation_pos (V_pos H (subset_closure ⟨t,ht,rfl⟩))
  have hf : ContinuousOn (fun t => Entropy.timeRate n p (dilation (supp z t))) (Ici 0) :=
    hc.rpow_const (fun _ ht => Or.inl (hpos _ ht).ne')
  have hg : ContinuousOn (fun t => Entropy.timeRate n p (a t)) (Ici 0) :=
    F.time.cont.rpow_const (fun _ _ => Or.inl (F.time.pos _).ne')
  apply ((hf.fun_mul (hg.inv₀ (fun _ _ => (Real.rpow_pos_of_pos (F.time.pos _) _).ne'))).comp
    F.time.inverse_cont F.time.maps).congr
  exact fun _ ht => F.rate_eq ht


theorem volumeTime_eq {b : ℝ ≃o ℝ} (hb : b 0 = 0)
    (hd : ∀ t, 0 ≤ t → HasDerivAt b (Entropy.timeRate n p (dilation (supp z t))) t)
    (ht : t ∈ D) : volumeTime p X t = b (r t) := by
  obtain ⟨ht₀,hs⟩ := F.time.domain.slab ht
  have he (u) (hu : u ∈ uIcc (0:ℝ) t) : HasDerivAt (b ∘ r) (volumeRate p X u) u := by
    rw [uIcc_of_le ht₀] at hu
    rw [F.rate_eq (hs hu)]
    exact (hd _ (F.time.maps (hs hu))).comp u (F.time.clock _ (hs hu))
  have hi : IntervalIntegrable (volumeRate p X) MeasureTheory.volume 0 t :=
    ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le ht₀]
      exact F.volumeRate_cont.mono hs)
  rw [volumeTime,intervalIntegral.integral_eq_sub_of_hasDerivAt he hi,
    Function.comp_apply,Function.comp_apply,F.time.zero,hb,sub_zero]

theorem volumeTime_deriv (ht : t ∈ D) :
    HasDerivWithinAt (volumeTime p X) (volumeRate p X t) D t := by
  obtain ⟨b,hb,hd⟩ := F.volume_clock
  have hd' : HasDerivAt (b ∘ r) (volumeRate p X t) t := by
    rw [F.rate_eq ht]
    exact (hd _ (F.time.maps ht)).comp t (F.time.clock t ht)
  exact hd'.hasDerivWithinAt.congr (fun _ hu => F.volumeTime_eq hb hd hu) (F.volumeTime_eq hb hd ht)

theorem volumeTime_deriv_pos (ht : t ∈ D) (ht₀ : 0 < t) :
    HasDerivAt (volumeTime p X) (volumeRate p X t) t := by
  apply (F.volumeTime_deriv ht).hasDerivAt
  rcases F.time.domain with h|⟨T,_,h⟩
  · rw [h]; exact Ici_mem_nhds ht₀
  · rw [h] at ht ⊢
    exact Ico_mem_nhds ht₀ ht.2

theorem volumeTime_mono : StrictMonoOn (volumeTime p X) D := by
  obtain ⟨b,hb,hd⟩ := F.volume_clock
  intro t ht u hu htu
  rw [F.volumeTime_eq hb hd ht,F.volumeTime_eq hb hd hu]
  exact b.strictMono (F.time.mono ht hu htu)

theorem volumeTime_range : volumeTime p X '' D = Ici 0 := by
  obtain ⟨b,hb,hd⟩ := F.volume_clock
  rw [Set.image_congr (show EqOn (volumeTime p X) (b ∘ r) D from
    fun _ ht => F.volumeTime_eq hb hd ht),image_comp,F.time.range,b.image_Ici,hb]

theorem volumeTime_end : Tendsto (fun t : D => volumeTime p X t.val) atTop atTop := by
  obtain ⟨b,hb,hd⟩ := F.volume_clock
  exact (b.tendsto_atTop.comp F.end_time).congr'
    (Eventually.of_forall fun t : D => (F.volumeTime_eq hb hd t.prop).symm)



theorem volume_multiplier_bound :
    ∃ M : ℝ, 0 < M ∧ ∀ t, 0 ≤ t →
      multiplier p (restrictSphere φ) (tilted z t) (scaledDensity z t) ≤ M := by
  let H := F.solution.estimates.some
  let A := Model n hn
  let Y := closure (z '' Ici 0)
  let J := Y ×ˢ (univ : Set (Sphere n))
  have hJ : IsCompact J :=
    (A.compact_of_bounds H.openSet H.contains H.smooth H.bound).prod isCompact_univ
  have hx (t : ℝ) (ht : 0 ≤ t) : z t ∈ Y := subset_closure ⟨t,ht,rfl⟩
  let : Nonempty (Sphere n) := directions_nonempty _
  have hne : J.Nonempty := (show Y.Nonempty from ⟨_,hx 0 le_rfl⟩).prod univ_nonempty
  have hc : ContinuousOn (fun x : Spherical.Space n × Sphere n =>
      dilation (Spherical.Space.S n x.1)) J :=
    (dilation_cont H).comp continuous_fst.continuousOn (fun _ hy => hy.1)
  have hc₁ := hc.fun_mul (joint A).1.continuousOn
  have hc₂ := (hc.pow n).fun_mul (joint A).2.continuousOn
  obtain ⟨x,hx',hmin⟩ := hJ.exists_isMinOn hne hc₁
  obtain ⟨y,_,hmax⟩ := hJ.exists_isMaxOn hne hc₁
  obtain ⟨w,_,hB⟩ := hJ.exists_isMaxOn hne hc₂
  have hl := mul_pos (dilation_pos (V_pos H hx'.1)) ((data H hx'.1).1 x.2)
  obtain ⟨M,hM,hm⟩ := uniform_multiplier_bound F.solution.evolution.contφ p hl
    (dilation (A.S y.1) * A.S y.1 y.2)
    (dilation (A.S w.1) ^ n * density A w.1 w.2)
  refine ⟨M,hM,fun t ht => hm (tilted z t) (scaledDensity z t) ?_ ?_⟩
  · intro u
    have hu : (z t,u) ∈ J := ⟨hx t ht,mem_univ _⟩
    have hmin' := hmin (a := (z t,u)) hu
    have hmax' := hmax (a := (z t,u)) hu
    exact ⟨hmin',hmax'⟩
  · intro u
    have hu : (z t,u) ∈ J := ⟨hx t ht,mem_univ _⟩
    have hb' := hB (a := (z t,u)) hu
    exact ⟨(mul_pos (pow_pos (dilation_pos (V_pos H hu.1)) n)
      ((data H hu.1).2.pos le_rfl u)).le,hb'⟩

/-- The volume-normalized support function in the paper's variable τ,
with its area density and the equation on p. 272. -/
theorem volume_normalized_equation :
    ∃ h σ : ℝ → Profile n,
      (∀ t ∈ D, h (volumeTime p X t) = ⇑(Embedding.support (rescale (X t)))) ∧
      ContinuousOn (Function.uncurry h) (Ici 0 ×ˢ univ) ∧
      ContinuousOn (Function.uncurry σ) (Ici 0 ×ˢ univ) ∧
      (∀ τ, 0 ≤ τ → V (h τ) = ball n ∧ HasDensity n (h τ) (σ τ) ∧ ∀ u, 0 < h τ u) ∧
      (∃ M : ℝ, 0 < M ∧ ∀ τ, 0 ≤ τ → multiplier p (restrictSphere φ) (h τ) (σ τ) ≤ M) ∧
      ∀ τ, 0 < τ → ∀ u, HasDerivAt (fun w => h w u)
        (RadiiFlow.speed p (φ u.val) (h τ u) (σ τ u) -
          h τ u * multiplier p (restrictSphere φ) (h τ) (σ τ)) τ := by
  obtain ⟨b,hb,hd⟩ := F.volume_clock
  let H := F.solution.estimates.some
  have E := F.solution.evolution
  have hb₀ : b.symm 0 = 0 := by simpa only [hb] using b.symm_apply_apply 0
  have hmap (τ : ℝ) (hτ : 0 ≤ τ) : 0 ≤ b.symm τ := hb₀ ▸ b.symm.monotone hτ
  have hx (τ) (hτ : 0 ≤ τ) : z (b.symm τ) ∈ closure (z '' Ici 0) :=
    subset_closure ⟨b.symm τ,hmap τ hτ,rfl⟩
  have hdpos (τ) (hτ : 0 ≤ τ) : 0 < dilation (supp z (b.symm τ)) := dilation_pos (V_pos H (hx τ hτ))
  let J := Ici (0:ℝ) ×ˢ (univ : Set (Sphere n))
  have hz : ContinuousOn (fun x : ℝ × Sphere n => z (b.symm x.1)) J :=
    E.cont.comp (b.symm.continuous.comp continuous_fst).continuousOn
      (fun x hx => hmap x.1 hx.1)
  have hc : ContinuousOn (fun x : ℝ × Sphere n => dilation (supp z (b.symm x.1))) J :=
    (dilation_cont H).comp hz (fun x h => hx x.1 h.1)
  have hf := hz.prodMk (continuous_snd.continuousOn (f := @Prod.snd ℝ (Sphere n)))
  refine ⟨fun τ => tilted z (b.symm τ),fun τ => scaledDensity z (b.symm τ),?_,?_,?_,?_,?_,?_⟩
  · intro t ht
    change tilted z (b.symm (volumeTime p X t)) = _
    rw [F.volumeTime_eq hb hd ht,b.symm_apply_apply,F.rescaled t ht]
    rfl
  · exact hc.fun_mul ((joint (Model n hn)).1.comp_continuousOn hf)
  · exact (hc.pow n).fun_mul ((joint (Model n hn)).2.comp_continuousOn hf)
  · intro τ hτ
    have h := E.motion (b.symm τ) (hmap τ hτ)
    exact ⟨normalized_volume H (hx τ hτ),h.1.scale (hdpos τ hτ),
      fun u => mul_pos (hdpos τ hτ) (h.2 u).1⟩
  · obtain ⟨M,hM,hm⟩ := F.volume_multiplier_bound
    exact ⟨M,hM,fun τ hτ => hm _ (hmap τ hτ)⟩
  · intro τ hτ u
    have hτ' : 0 < b.symm τ := hb₀ ▸ b.symm.strictMono hτ
    have ht : 0 < Entropy.timeRate n p (dilation (supp z (b.symm τ))) :=
      Real.rpow_pos_of_pos (hdpos τ hτ.le) _
    have hi := HasDerivAt.of_local_left_inverse (b.symm.continuous.continuousAt (x := τ))
      (hd _ hτ'.le) ht.ne' (Eventually.of_forall b.apply_symm_apply)
    apply ((tilted_derivative E H hτ' u).comp τ hi).congr_deriv
    rw [mul_comm _ _⁻¹, inv_mul_cancel_left₀ ht.ne']

end Path
end UnifiedFlow
