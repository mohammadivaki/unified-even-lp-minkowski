module

public import UnifiedFlow.WeakEntropyNear
public import UnifiedFlow.WeakMeasureLimit

@[expose] public section
noncomputable section
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open Set Filter Topology MeasureTheory
open RadiiFlow RadiiFlow.Parabolic RadiiFlow.Entropy
namespace UnifiedFlow.WeakEntropy
variable {n : ℕ} {p a b : ℝ} {φ : Profile n} {z : ℝ → Spherical.Space n}
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 180000

variable {hn : 0 < n} {B J : ℕ → ConvexBody (Ambient n)}
    {K L : ConvexBody (Ambient n)} {w t : ℕ → ℝ}

/-- The expanding part of the speed is positive. Only the multiplier can
decrease the support in the auxiliary normalization. -/
theorem forward_bound (F : RadiiFlow.Orbit.Evolution hn p φ z)
    (ha : 0 < a) (hh : ∀ t, 0 ≤ t → ∀ u, supp z t u ∈ Icc a b) :
    ∃ C : ℝ, ∀ x y, 0 ≤ x → x ≤ y → ∀ u, supp z x u - C*(y-x) ≤ supp z y u := by
  let _ : Nonempty (Sphere n) := directions_nonempty _
  let M := b^(n+1) * ((dω n).real univ / mass (dω n) φ)
  have he (r) (hr : 0 ≤ r) : RadiiFlow.eta φ (supp z r) (dens n z r) ≤ M :=
    (eta_comparison le_rfl F.contφ F.posφ ⟨z r,rfl⟩ (F.motion _ hr).1 ha (hh r hr)).2
  obtain ⟨u⟩ := directions_nonempty n
  have hb := ha.trans_le ((hh 0 le_rfl u).1.trans (hh 0 le_rfl u).2)
  have hm : 0 < M := mul_pos (pow_pos hb _)
    (div_pos (omega_pos (dω n)) (mass_pos (dω n) F.contφ F.posφ))
  refine ⟨b*M,fun x y hx hxy u => ?_⟩
  let h := fun r => supp z r u
  have hd (r) (hr : r ∈ interior (Ici (0:ℝ))) :
      HasDerivAt h (RadiiFlow.speed p (φ u) (supp z r u) (dens n z r u) -
        h r * RadiiFlow.eta φ (supp z r) (dens n z r)) r :=
    ((F.motion r (interior_subset hr)).2 u).2.hasDerivAt (mem_interior_iff_mem_nhds.mp hr)
  have hc : ContinuousOn h (Ici 0) :=
    fun r hr => ((F.motion r hr).2 u).2.continuousWithinAt
  have h₁ (r) (hr : r ∈ interior (Ici (0:ℝ))) : -(b*M) ≤ deriv h r := by
    have hr' : 0 ≤ r := interior_subset hr
    have hp := ha.trans_le (hh r hr' u).1
    have hs : 0 < RadiiFlow.speed p (φ u) (supp z r u) (dens n z r u) :=
      mul_pos (mul_pos (F.posφ _) (Real.rpow_pos_of_pos hp _)) ((F.motion _ hr').1.pos le_rfl _)
    have hη : h r * RadiiFlow.eta φ (supp z r) (dens n z r) ≤ b * M :=
      (mul_le_mul_of_nonneg_left (he r hr') hp.le).trans
        (mul_le_mul_of_nonneg_right (hh r hr' u).2 hm.le)
    rw [(hd _ hr).deriv]
    linarith
  have hu := (convex_Ici (0:ℝ)).mul_sub_le_image_sub_of_le_deriv hc
    (fun r hr => (hd r hr).differentiableAt.differentiableWithinAt) h₁
    x hx y (hx.trans hxy) hxy
  change h x - _ ≤ h y
  linarith

/-- A strictly increasing integrand in all three cases of the conserved
moment. We only evaluate it at supports at least a. -/
private def potential (p a x : ℝ) :=
  if p = 0 then Real.log (max a x) else (max a x) ^ p / p

private theorem potential_cont (p : ℝ) (ha : 0 < a) : Continuous (potential p a) := by
  have h : Continuous (fun x : ℝ => max a x) := continuous_const.max continuous_id
  have hp (x : ℝ) := (ha.trans_le (le_max_left a x)).ne'
  by_cases he : p = 0
  · unfold potential
    simp only [ite_eq_left he]
    exact h.log hp
  · unfold potential
    simp only [ite_eq_right he]
    exact (h.rpow_const (p:=p) (fun x => Or.inl (hp x))).div_const p

private theorem potential_lt (p : ℝ) {x y : ℝ} (ha : 0 < a) (hx : a ≤ x) (hxy : x < y) :
    potential p a x < potential p a y := by
  have hp := ha.trans_le hx
  simp only [potential,max_eq_right hx,max_eq_right (hx.trans hxy.le)]
  split_ifs with h
  · exact Real.log_lt_log hp hxy
  rcases lt_or_gt_of_ne h with h|h
  · rw [div_eq_mul_inv,div_eq_mul_inv]
    exact mul_lt_mul_of_neg_right (Real.rpow_lt_rpow_of_neg hp hxy h) (inv_lt_zero'.mpr h)
  · exact (div_lt_div_iff_of_pos_right h).mpr (Real.rpow_lt_rpow hp.le hxy h)

private def integral (p a : ℝ) (φ h : Profile n) :=
  ∫ u, potential p a (h u) / φ u ∂dω n

private theorem conserved (F : RadiiFlow.Orbit.Evolution hn p φ z)
    (hh : ∀ t, 0 ≤ t → ∀ u, supp z t u ∈ Icc a b) {r : ℝ} (hr : 0 ≤ r) :
    integral p a φ (supp z r) = integral p a φ (supp z 0) := by
  let _ : Nonempty (Sphere n) := directions_nonempty _
  by_cases he : p = 0
  · subst p
    have G := flow_of_normalized hn le_rfl F.contφ F.posφ F.path F.motion
    have h := logMoment_conserved (μ := dω n) G hr (fun _ hx => hx.1)
    simp only [integral,potential,max_eq_right (hh _ hr _).1,
      max_eq_right (hh 0 le_rfl _).1]
    exact h
  have hi (s) (hs : 0 ≤ s) : integral p a φ (supp z s) =
      moment (dω n) φ p (supp z s) / p := by
    rw [integral,moment,← integral_div]
    apply integral_congr_ae
    filter_upwards with u
    rw [potential,ite_eq_right he,max_eq_right (hh _ hs u).1,div_right_comm]
  rw [hi _ hr,hi _ le_rfl]
  exact congrArg (· / p) ((F.conserved hr).trans F.init.symm)

private theorem limiting_moment (F : RadiiFlow.Orbit.Evolution hn p φ z)
    (ha : 0 < a) (hh : ∀ t, 0 ≤ t → ∀ u, supp z t u ∈ Icc a b)
    (hw : ∀ i, 0 ≤ w i) (hB : ∀ i, ∀ u : Sphere n, (B i).innerSupportFun u.val = supp z (w i) u)
    (hK : Tendsto B atTop (𝓝 K)) :
    integral p a φ (fun u => K.innerSupportFun u.val) = integral p a φ (supp z 0) := by
  let g := fun (Q : ConvexBody (Ambient n)) (u : Sphere n) =>
    potential p a (Q.innerSupportFun u.val) / φ u
  have hc : Continuous g.uncurry :=
    ((potential_cont p ha).comp WeakMeasure.support_continuous).div
      (F.contφ.comp continuous_snd) (fun x => (F.posφ x.2).ne')
  have hi : ContinuousOn (fun Q => ∫ u, g Q u ∂dω n) univ :=
    continuousOn_integral_of_compact_support isCompact_univ hc.continuousOn
      (fun _ x _ hx => (hx (mem_univ x)).elim)
  apply tendsto_nhds_unique ((hi.continuousAt univ_mem).tendsto.comp hK)
  apply tendsto_const_nhds.congr'
  filter_upwards with i
  have h : (fun u : Sphere n => (B i).innerSupportFun u.val) = supp z (w i) := funext (hB i)
  change _ = integral p a φ (fun u => (B i).innerSupportFun u.val)
  rw [h,conserved F hh (hw i)]

private theorem ordered_unique (ha : 0 < a) (hc : Continuous φ) (hp : ∀ u, 0 < φ u)
    (hK : ∀ u : Sphere n, a ≤ K.innerSupportFun u.val)
    (hle : ∀ u : Sphere n, K.innerSupportFun u.val ≤ L.innerSupportFun u.val)
    (he : integral p a φ (fun u => K.innerSupportFun u.val) =
      integral p a φ (fun u => L.innerSupportFun u.val)) : K = L := by
  let f (Q : ConvexBody (Ambient n)) (u : Sphere n) :=
    potential p a (Q.innerSupportFun u.val) / φ u
  have hf (Q) : Continuous (f Q) :=
    ((potential_cont p ha).comp (Convex.continuous_innerSupportFun_sphere Q)).div
      hc (fun u => (hp u).ne')
  have ht (u : Sphere n) (hu : K.innerSupportFun u.val < L.innerSupportFun u.val) :
      f K u < f L u := (div_lt_div_iff_of_pos_right (hp u)).mpr (potential_lt p ha (hK u) hu)
  have hn (u) : 0 ≤ f L u - f K u := by
    refine sub_nonneg.mpr ?_
    rcases (hle u).eq_or_lt with h|h
    · simp [f,h]
    · exact (ht u h).le
  have hs : (fun u : Sphere n => K.innerSupportFun u.val) =
      (fun u : Sphere n => L.innerSupportFun u.val) := by
    funext u
    refine (hle u).eq_of_not_lt (fun hu => ?_)
    have hd := (hf L).fun_sub (hf K)
    have hpos := integral_pos_of_integrable_nonneg_ne_zero (μ := dω n) hd (int_of_cont hd)
      hn (sub_pos.mpr (ht u hu)).ne'
    rw [integral_sub (int_of_cont (hf L)) (int_of_cont (hf K))] at hpos
    exact (sub_pos.mp hpos).ne he
  apply SetLike.coe_injective
  rw [← Convex.wulffShape_innerSupportFun_eq K,← Convex.wulffShape_innerSupportFun_eq L,hs]

/-- Vanishing forward time shifts preserve a Hausdorff limit. The equation
gives the ordering of the limiting supports. Equality follows from the
conserved moment, including the logarithmic case. -/
theorem same_limit (hn : 0 < n) (F : RadiiFlow.Orbit.Evolution hn p φ z)
    {a b : ℝ} (ha : 0 < a) (hh : ∀ t, 0 ≤ t → ∀ u, supp z t u ∈ Icc a b)
    {w t : ℕ → ℝ} (hw : ∀ i, 0 ≤ w i) (ht : ∀ i, 0 ≤ t i)
    (hle : ∀ᶠ i in atTop, w i ≤ t i) (hd : Tendsto (fun i => t i - w i) atTop (𝓝 0))
    {B J : ℕ → ConvexBody (Ambient n)} {K L : ConvexBody (Ambient n)}
    (hB : ∀ i, ∀ u : Sphere n, (B i).innerSupportFun u.val = supp z (w i) u)
    (hJ : ∀ i, ∀ u : Sphere n, (J i).innerSupportFun u.val = supp z (t i) u)
    (hK : Tendsto B atTop (𝓝 K)) (hL : Tendsto J atTop (𝓝 L)) :
    K = L := by
  obtain ⟨C,hC⟩ := forward_bound F ha hh
  have limK (u : Sphere n) : Tendsto (fun i => (B i).innerSupportFun u.val) atTop
      (𝓝 (K.innerSupportFun u.val)) :=
    WeakMeasure.support_continuous.continuousAt.tendsto.comp (hK.prodMk_nhds tendsto_const_nhds)
  have limL (u : Sphere n) : Tendsto (fun i => (J i).innerSupportFun u.val) atTop
      (𝓝 (L.innerSupportFun u.val)) :=
    WeakMeasure.support_continuous.continuousAt.tendsto.comp (hL.prodMk_nhds tendsto_const_nhds)
  have hk (u : Sphere n) : a ≤ K.innerSupportFun u.val :=
    ge_of_tendsto (limK u) (Eventually.of_forall fun i => by rw [hB]; exact (hh _ (hw i) u).1)
  have h (u : Sphere n) : K.innerSupportFun u.val ≤ L.innerSupportFun u.val := by
    have he := (limK u).sub (hd.const_mul C)
    rw [mul_zero,sub_zero] at he
    refine le_of_tendsto_of_tendsto he (limL u) ?_
    filter_upwards [hle] with i hi
    rw [hB,hJ]
    exact hC _ _ (hw i) hi u
  exact ordered_unique ha F.contφ F.posφ hk h
    ((limiting_moment F ha hh hw hB hK).trans (limiting_moment F ha hh ht hJ hL).symm)

end UnifiedFlow.WeakEntropy
