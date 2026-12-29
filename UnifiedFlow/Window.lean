module

public import UnifiedFlow.Expansion
public import UnifiedFlow.BoundsVolume

@[expose] public section
noncomputable section
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

open RadiiFlow
namespace UnifiedFlow
open RadiiFlow.Motion Parabolic
namespace WindowEstimate
variable {n : ℕ} {p t T δ c : ℝ} {D : Set ℝ} {φ : Profile n} {H S : ℝ → Profile n}
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 200000

/-- The rescaling of (1-2) on p. 271. Here c is the spatial dilation. -/
def rate (n : ℕ) (p c : ℝ) := c ^ (1+(n:ℝ)-p)
def clock (n : ℕ) (p c t s : ℝ) := t + rate n p c * s

def hbar (p c t : ℝ) (H : ℝ → Profile n) (s : ℝ) (u : Sphere n) :=
  c * H (clock n p c t s) u

def sbar (p c t : ℝ) (S : ℝ → Profile n) (s : ℝ) (u : Sphere n) :=
  c^n * S (clock n p c t s) u

theorem scales {E : Set ℝ} (hc : 0 < c) (hf : ExpandsOn n p φ D H S)
    (hm : MapsTo (clock n p c t) E D) :
    ExpandsOn n p φ E (hbar p c t H) (sbar p c t S) := by
  intro s hs
  obtain ⟨hσ,he⟩ := hf _ (hm hs)
  refine ⟨hσ.scale hc,fun u => ⟨mul_pos hc (he u).1,?_⟩⟩
  have hd : HasDerivAt (clock n p c t) (rate n p c) s := by
    exact ((((hasDerivAt_id' s).const_mul (rate n p c)).const_add t)).congr_deriv (mul_one _)
  apply (((he u).2.comp s hd.hasDerivWithinAt hm).const_mul c).congr_deriv
  unfold hbar sbar
  rw [speed_eq _ _ _ (mul_pos hc (he u).1),rate_scale hc (he u).1,
    speed_eq _ _ _ (he u).1]
  unfold rate
  ring

theorem smooth (hD : Lifetime D) (ht : t ∈ D) (hc : 0 < c) (hT : 0 < T)
    (h : clock n p c t T ∈ D) (hs : ∀ t ∈ D, 0 < t → Local.SmoothOn t H) :
    Local.SmoothOn T (hbar p c t H) := by
  let k := rate n p c
  have hk : 0 < k := Real.rpow_pos_of_pos hc _
  have ht₀ := (hD.slab ht).1
  have he : 0 < clock n p c t T := add_pos_of_nonneg_of_pos ht₀ (mul_pos hk hT)
  obtain ⟨g,hg,hg',hg''⟩ := hs _ h he
  refine ⟨fun s v => c * g (clock n p c t s) v,fun _ _ => by dsimp only; rw [hg]; rfl,
    fun _ _ _ hr => by dsimp only; rw [hg' _ _ _ hr],?_⟩
  intro s hs u
  have hm (r) (hr : r ∈ Icc 0 T) : clock n p c t r ∈ Icc 0 (clock n p c t T) :=
    ⟨add_nonneg ht₀ (mul_nonneg hk.le hr.1),add_le_add_right
      (mul_le_mul_of_nonneg_left hr.2 hk.le) _⟩
  have Hc : ContDiff ℝ ∞ (fun w : ℝ × Ambient n => (clock n p c t w.1,w.2)) :=
    (contDiff_const.add (contDiff_const.mul contDiff_fst)).prodMk contDiff_snd
  have hmap : MapsTo (fun w : ℝ × Ambient n => (clock n p c t w.1,w.2))
      (Icc 0 T ×ˢ univ) (Icc 0 (clock n p c t T) ×ˢ univ) :=
    fun _ hw => ⟨hm _ hw.1,mem_univ _⟩
  have hh := (hg'' _ (hm s hs) u).comp (s,u.val) Hc.contDiffWithinAt hmap
  exact contDiffWithinAt_const.mul hh

/-- The intermediate value argument on p. 272. It suffices to work on
[0,s] since the value at s is already positive. -/
theorem covers {a : ℝ → ℝ} (hD : Lifetime D) (hc : ContinuousOn a D)
    (ha : ∀ t ∈ D, 0 < a t) (hδ : 0 < δ)
    {s : ℝ} (hs : s ∈ D) (h : a 0 * δ ≤ s) :
    ∃ t ∈ D, t ≤ s ∧ t + a t * δ = s := by
  obtain ⟨hp,hi⟩ := hD.slab hs
  have H : ContinuousOn (fun t => t + a t * δ) (Icc 0 s) :=
    continuousOn_id.add ((hc.mono hi).mul continuousOn_const)
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc hp H
    (show s ∈ Icc (0+a 0*δ) (s+a s*δ) from
      ⟨by simpa using h,le_add_of_nonneg_right (mul_pos (ha _ hs) hδ).le⟩)
  exact ⟨t,hi ht,ht.2,he⟩


/-- The outer ball started at radius R stays strictly inside the ball of
radius 2R on a time interval independent of the starting hypersurface. -/
theorem short_interval {R : ℝ} (hR : 0 < R) (q b : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ Icc 0 δ,
      0 < R^q + s*q*b ∧ radius q R b s < 2*R := by
  have hh : 0 < R^q + (0:ℝ)*q*b := by simpa using Real.rpow_pos_of_pos hR q
  have h₀ : radius q R b 0 < 2*R := by rw [radius_zero hR]; linarith
  have hc : Continuous (fun t => R^q + t*q*b) := by fun_prop
  have he := (hc.continuousAt.eventually (Ioi_mem_nhds hh)).and
    ((radius_deriv hR hh).continuousAt.eventually (Iio_mem_nhds h₀))
  obtain ⟨δ,hδ,hi⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨δ/2,by positivity,fun s hs => hi ?_⟩
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg hs.1]
  linarith [hs.2]

theorem uniform_window {R l : ℝ} (hR : 0 < R) (cp : Continuous φ) (hp : ∀ u, 0 < φ u)
    (p : ℝ) : ∃ δ : ℝ, 0 < δ ∧ ∀ (D : Set ℝ) (H S : ℝ → Profile n), Lifetime D →
      ExpandsOn n p φ D H S → ContinuousOn H.uncurry (D ×ˢ univ) →
      ContinuousOn S.uncurry (D ×ˢ univ) → (∀ u, H 0 u ∈ Icc l R) →
      ∀ s ∈ D, s ≤ δ → ∀ u, H s u ∈ Icc l (2*R) := by
  obtain ⟨b,hb⟩ := isCompact_univ.exists_bound_of_continuousOn cp.continuousOn
  have hb' (u) : φ u ≤ b := (Real.le_norm_self _).trans (hb _ (mem_univ _))
  obtain ⟨δ,hδ,h⟩ := short_interval hR (p-(n:ℝ)-1) b
  refine ⟨δ,hδ,?_⟩
  intro D H S hD hf ch cs h₀ s hs hs' u
  have ht := (hD.slab hs).1
  refine ⟨(h₀ u).1.trans (increasing hD hf hp u hD.initial hs ht),?_⟩
  exact (outer_ball hb' hp cp hR hf ch cs (fun v => (h₀ v).2) hD hs
    (fun t h' => (h t ⟨h'.1,h'.2.trans hs'⟩).1) rfl u).trans (h s ⟨ht,hs'⟩).2.le


/-- The window of existence for a dilation at time t. -/
def interval (D : Set ℝ) (n : ℕ) (p c t : ℝ) :=
  {s : ℝ | 0 ≤ s ∧ clock n p c t s ∈ D}

theorem domain (hD : Lifetime D) (ht : t ∈ D) (hc : 0 < c) (n : ℕ) (p : ℝ) :
    Lifetime (interval D n p c t) := by
  have hr : 0 < rate n p c := Real.rpow_pos_of_pos hc _
  rcases hD with rfl|⟨b,hb,rfl⟩
  · left
    ext s
    exact ⟨fun h => h.1,fun h => ⟨h,add_nonneg ht (mul_nonneg hr.le h)⟩⟩
  right
  refine ⟨(b-t)/rate n p c,div_pos (sub_pos.mpr ht.2) hr,?_⟩
  ext s
  constructor
  · intro h
    exact ⟨h.1,(lt_div_iff₀ hr).mpr (by rw [mul_comm]; exact lt_sub_iff_add_lt'.mpr h.2.2)⟩
  · intro h
    have hh := (lt_div_iff₀ hr).mp h.2
    rw [mul_comm] at hh
    exact ⟨h.1,add_nonneg ht.1 (mul_nonneg hr.le h.1),lt_sub_iff_add_lt'.mp hh⟩

theorem continuous {A : ℝ → Profile n} (h : ContinuousOn A.uncurry (D ×ˢ univ)) (d : ℝ) :
    ContinuousOn (fun w : ℝ × Sphere n => d * A (clock n p c t w.1) w.2)
      (interval D n p c t ×ˢ univ) := by
  have hc : Continuous (fun w : ℝ × Sphere n => (clock n p c t w.1,w.2)) :=
    (continuous_const.add (continuous_const.mul continuous_fst)).prodMk continuous_snd
  exact continuousOn_const.mul (h.comp hc.continuousOn (fun _ hw => ⟨hw.1.2,mem_univ _⟩))

theorem available {R : ℝ} (hc : 0 < c) (hD : Lifetime D) (ht : t ∈ D)
    (hf : ExpandsOn n p φ D H S) (hp : ∀ u, 0 < φ u)
    (hex : ∀ M : ℝ, ∃ t ∈ D, ∀ u, M < H t u)
    (hu : ∀ s ∈ interval D n p c t, s ≤ δ → ∀ u, hbar p c t H s u ≤ R) :
    clock n p c t δ ∈ D ∨ δ < 0 := by
  by_cases h : δ < 0
  · exact Or.inr h
  left
  obtain ⟨u⟩ := directions_nonempty n
  have h₀ := (hD.slab ht).1
  have hr : 0 < rate n p c := Real.rpow_pos_of_pos hc _
  obtain ⟨s,hs,hh⟩ := hex (R/c)
  have he : t < s := by
    by_contra! hst
    have hz : (0:ℝ) ∈ interval D n p c t := (domain hD ht hc n p).initial
    have hb := hu 0 hz (le_of_not_gt h) u
    simp only [hbar,clock,mul_zero,add_zero] at hb
    exact (hh u).not_ge ((increasing hD hf hp u hs ht hst).trans
      ((le_div_iff₀ hc).mpr (by rwa [mul_comm])))
  let y := (s-t)/rate n p c
  have hy : 0 ≤ y := (div_pos (sub_pos.mpr he) hr).le
  have he' : clock n p c t y = s := by
    unfold clock y
    rw [mul_div_cancel₀ _ hr.ne']
    ring
  have hδ : δ < y := by
    by_contra! h'
    have hb := hu y ⟨hy,by rwa [he']⟩ h' u
    rw [hbar,he'] at hb
    exact (hh u).not_ge ((le_div_iff₀ hc).mpr (by rwa [mul_comm]))
  exact (hD.slab hs).2 ⟨add_nonneg h₀ (mul_nonneg hr.le (le_of_not_gt h)),
    (add_le_add_right (mul_le_mul_of_nonneg_left hδ.le hr.le) t).trans_eq he'⟩

end WindowEstimate
end UnifiedFlow
