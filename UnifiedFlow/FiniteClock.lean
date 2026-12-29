module

public import UnifiedFlow.Lemma6
public import RadiiFlow.StretchSmooth
public import RadiiFlow.EstimatesComparison
public import RadiiFlow.MotionGeometry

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

/-- A single dilation on the whole half-open interval. Extend the coefficient
constantly to the left of zero and by zero to the right of T. Only continuity
of the dilation is needed at T. -/
theorem dilation {g : ℝ → ℝ} {M : ℝ} (hT : 0 < T) (hM : 0 < M)
    (hc : ContinuousOn g (Ico 0 T)) (hg : ∀ s ∈ Ico 0 T, g s ∈ Icc 0 M) :
    ∃ A : ℝ → ℝ, Continuous A ∧ (∀ s, 0 < A s) ∧ A 0 = 1 ∧
      ∀ s ∈ Ico 0 T, A s = Real.exp (∫ τ in (0:ℝ)..s, g τ) ∧
        A s ∈ Icc 1 (Real.exp (M*T)) ∧ HasDerivAt A (A s * g s) s := by
  classical
  let G := (Iio T).piecewise (fun s => g (max (0:ℝ) s)) (fun _ => 0)
  have he (s) (hs : s ∈ Iio T) : max (0:ℝ) s ∈ Ico 0 T :=
    ⟨le_max_left _ _,max_lt hT hs⟩
  have hc' : ContinuousOn (fun s => g (max (0:ℝ) s)) (Iio T) :=
    hc.comp (continuous_const.max continuous_id).continuousOn (fun s hs => he s hs)
  have hm : Measurable G :=
    hc'.measurable_piecewise continuousOn_const measurableSet_Iio
  have hb (s : ℝ) : G s ∈ Icc 0 M := by
    by_cases h : s ∈ Iio T
    · simpa only [G,piecewise_eq_of_mem _ _ _ h] using hg _ (he s h)
    · simp [G,h,hM.le]
  have hi (x y : ℝ) : IntervalIntegrable G volume x y := by
    refine (intervalIntegrable_const (c := M)).mono_fun' hm.aestronglyMeasurable ?_
    exact Eventually.of_forall fun s => by
      simpa only [Real.norm_eq_abs,abs_of_nonneg (hb s).1] using (hb s).2
  let A := fun s => Real.exp (∫ τ in (0:ℝ)..s, G τ)
  refine ⟨A,(intervalIntegral.continuous_primitive hi 0).rexp,
    fun _ => Real.exp_pos _,by simp [A],fun s hs => ?_⟩
  have heq (τ) (hτ : τ ∈ Ico 0 T) : G τ = g τ := by
    simp [G,hτ.2,max_eq_right hτ.1]
  refine ⟨congrArg Real.exp (intervalIntegral.integral_congr ?_),⟨?_,?_⟩,?_⟩
  · rw [uIcc_of_le hs.1]
    exact fun τ hτ => heq _ ⟨hτ.1,hτ.2.trans_lt hs.2⟩
  · apply Real.one_le_exp_iff.mpr
    exact intervalIntegral.integral_nonneg hs.1 (fun s _ => (hb s).1)
  · apply Real.exp_le_exp.mpr
    have hu := intervalIntegral.integral_mono_on hs.1 (hi 0 s)
      (intervalIntegrable_const (c := M)) (fun τ _ => (hb τ).2)
    simpa [intervalIntegral.integral_const,mul_comm] using
      hu.trans (show (∫ _ in (0:ℝ)..s, M) ≤ M*T by
        simpa [mul_comm] using mul_le_mul_of_nonneg_left hs.2.le hM.le)
  · have hcont : ContinuousAt G s := by
      have h : Iio T ∈ 𝓝 s := Iio_mem_nhds hs.2
      apply (hc'.continuousAt h).congr
      filter_upwards [h] with τ hτ
      simp [G,hτ]
    have hd := (intervalIntegral.integral_hasDerivAt_right (hi 0 s)
      hm.stronglyMeasurable.stronglyMeasurableAtFilter hcont).exp
    rw [heq s hs] at hd
    exact hd

variable {A r : ℝ → ℝ}

/-- The physical time domain is the preimage of the auxiliary interval.
The bound for physical time is uniform up to the open endpoint. -/
structure Change (n : ℕ) (p T : ℝ) (A r : ℝ → ℝ) (D : Set ℝ) : Prop where
  window : Motion.Window D
  zero : r 0 = 0
  mono : StrictMonoOn r D
  range : r '' D = Ico 0 T
  clock : ∀ t ∈ D, HasDerivAt r (Entropy.timeRate n p (A (r t)))⁻¹ t
  bounded : ∃ L > 0, ∀ t ∈ D, t ≤ L

theorem change {R : ℝ} (n : ℕ) (p : ℝ) (hT : 0 < T) (hc : Continuous A)
    (hp : ∀ t, 0 < A t) (ha : ∀ t ∈ Ico 0 T, A t ∈ Icc 1 R) :
    ∃ (D : Set ℝ) (r : ℝ → ℝ), Change n p T A r D := by
  have cp : Continuous (fun t => Entropy.timeRate n p (A t)) :=
    hc.rpow_const (fun t => Or.inl (hp t).ne')
  obtain ⟨E,r,hE,hr,hm,hi,hd⟩ := inverse_clock cp (fun t => Real.rpow_pos_of_pos (hp t) _)
  let D := {t | t ∈ E ∧ r t < T}
  have h₀ : (0:ℝ) ∈ D := ⟨hE.initial,by rwa [hr]⟩
  have hz (t) (ht : t ∈ D) : 0 ≤ t := (hE.slab ht.1).1
  have hr' : MapsTo r D (Ico 0 T) :=
    fun t ht => ⟨hr ▸ hm.monotoneOn hE.initial ht.1 (hz t ht),ht.2⟩
  have hcov : r '' D = Ico 0 T := by
    refine Subset.antisymm hr'.image_subset ?_
    intro s hs
    have : s ∈ r '' E := by rw [hi]; exact hs.1
    obtain ⟨t,ht,rfl⟩ := this
    exact ⟨t,⟨ht,hs.2⟩,rfl⟩
  have hw : Motion.Window D := by
    refine ⟨h₀,hz,fun t ht => ?_⟩
    obtain ⟨s,hs,hs'⟩ := exists_between ht.2
    have : s ∈ r '' D := by rw [hcov]; exact ⟨(hr' ht).1.trans hs.le,hs'⟩
    obtain ⟨u,hu,rfl⟩ := this
    refine ⟨u,hu,hm.lt_iff_lt ht.1 hu.1 |>.mp hs,fun v hv => ?_⟩
    have he := (hE.slab hu.1).2 hv
    exact ⟨he,(hm.monotoneOn he hu.1 hv.2).trans_lt hu.2⟩
  refine ⟨D,r,hw,hr,hm.mono (fun _ h => h.1),hcov,fun t ht => hd _ ht.1,?_⟩
  have cc : ContinuousOn (fun x => (Entropy.timeRate n p x)⁻¹) (Icc 1 R) :=
    ((continuousOn_id (s := Icc 1 R)).rpow_const (p := -(1+(n:ℝ)-p)) (fun _ h => Or.inl (zero_lt_one.trans_le h.1).ne')).inv₀
      (fun _ h => (Real.rpow_pos_of_pos (zero_lt_one.trans_le h.1) _).ne')
  obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn ⟨_,ha _ (hr' h₀)⟩ cc
  let m := (Entropy.timeRate n p x)⁻¹
  have hpos : 0 < m := inv_pos.mpr (Real.rpow_pos_of_pos (zero_lt_one.trans_le hx.1) _)
  refine ⟨T/m,div_pos hT hpos,fun t ht => ?_⟩
  have hder (u) (hu : u ∈ Icc 0 t) := hd u (hw.slab ht hu).1
  have hsub := (convex_Icc 0 t).mul_sub_le_image_sub_of_le_deriv
    (f := r) (C := m) (fun u hu => (hder u hu).continuousAt.continuousWithinAt)
    (fun u hu => (hder u (interior_subset hu)).differentiableAt.differentiableWithinAt)
    (fun u hu => by
      rw [(hder u (interior_subset hu)).deriv]
      exact hmin (ha _ (hr' (hw.slab ht (interior_subset hu))))) 0
      (left_mem_Icc.mpr (hz t ht)) t (right_mem_Icc.mpr (hz t ht)) (hz t ht)
  rw [hr,sub_zero,sub_zero,mul_comm] at hsub
  exact (le_div_iff₀ hpos).mpr (hsub.trans (hr' ht).2.le)

end FiniteClock
end UnifiedFlow
