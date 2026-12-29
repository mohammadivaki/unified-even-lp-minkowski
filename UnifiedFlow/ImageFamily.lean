module

public import UnifiedFlow.ImagePassage
public import UnifiedFlow.ImageFlowMoment
public import UnifiedFlow.WeakRescaleBody

/-! # The evolving body and its curvature image, Lemmas 5.2 and 5.3 -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow
open RadiiFlow.Parabolic

namespace UnifiedFlow.Image
open RadiiFlow.Entropy

variable {n : ℕ} {p a b c t : ℝ} {hn : 0 < n} {g : Profile n}
    {K J : ConvexBody (Ambient n)} {C L : ℝ → ConvexBody (Ambient n)}
    {z : ℝ → Spherical.Space n}
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 200000

structure Family (hn : 0 < n) (p : ℝ) (g : Profile n) (z : ℝ → Spherical.Space n)
    (C L : ℝ → ConvexBody (Ambient n)) : Prop where
  flow : RadiiFlow.Orbit.Evolution hn p g z
  support : ∀ t, 0 ≤ t → ∀ u : Sphere n, (C t).innerSupportFun u.val = supp z t u
  image : ∀ t, 0 ≤ t → IsImage p g (C t) (L t)

theorem family (F : RadiiFlow.Orbit.Evolution hn p g z)
    (he : Centered p g (supp z 0)) :
    ∃ C L, Family hn p g z C L := by
  let _ : Nonempty (Sphere n) := directions_nonempty n
  have E := flow_of_normalized hn F.dim F.contφ F.posφ F.path F.motion
  have center₀ (s : ℝ) (hs : 0 ≤ s) : Centered p g (supp z s) :=
    centered_preserved hn (convex_Ici _) le_rfl F.path
      (fun r hr => (F.motion r hr).1) E he hs hs
  choose C hC using fun t : ℝ => WeakMeasure.exists_slice F (le_max_left 0 t)
  have hc (t) (ht : 0 ≤ t) (u : Sphere n) : (C t).innerSupportFun u.val = supp z t u := by
    rw [hC,max_eq_right ht]
  have hi (s) (hs : 0 ≤ s) : ∃ J, IsImage p g (C s) J := by
    have hu : supportFn (C s) = supp z s := funext (hc s hs)
    have h₀ : (0 : Ambient n) ∈ interior (C s : Set (Ambient n)) := by
      rw [← Convex.wulffShape_innerSupportFun_eq (C s)]
      refine Convex.zero_mem_interior_wulffShape (Convex.continuous_innerSupportFun_sphere _) ?_
      intro u
      rw [hc s hs]
      exact ((F.motion s hs).2 u).1
    exact exists_image hn F.contφ F.posφ h₀ (by rw [hu]; exact F.conserved hs)
      (by rw [hu]; exact center₀ s hs)
  choose L hL using fun t : ℝ => hi (max 0 t) (le_max_left _ _)
  exact ⟨C,L,F,hc,fun t ht => by simpa only [max_eq_right ht] using hL t⟩

namespace Family
variable (P : Family hn p g z C L)
include P

theorem cont (ht : 0 < t) : ContinuousAt C t := by
  have hc : ContinuousAt (fun s => Spherical.Space.S n (z s)) t :=
    (Spherical.Space.S n).continuous.continuousAt.comp (P.flow.cont.continuousAt (Ici_mem_nhds ht))
  have hs : ContinuousAt (fun s => WeakRescale.sh (C s)) t :=
    hc.congr (Eventually.mono (show ∀ᶠ s in 𝓝 t, s ∈ Ici 0 from Ici_mem_nhds ht)
      fun s h => (ContinuousMap.ext (P.support s h)).symm)
  rw [ContinuousAt,tendsto_iff_dist_tendsto_zero] at hs ⊢
  simpa only [WeakRescale.metric] using hs

theorem image_cont (ht : 0 < t) : ContinuousAt L t :=
  continuous_at_image hn P.flow.contφ P.flow.posφ (P.cont ht)
    (Eventually.mono (show ∀ᶠ s in 𝓝 t, s ∈ Ici 0 from Ici_mem_nhds ht) P.image)

theorem measure (ht : 0 ≤ t) :
    ConvexBody.areaMeasure n (L t) = (dω n).withDensity
      (fun u => ENNReal.ofReal ((Image.eta n g z t • H P.flow t) u)) := by
  rw [(P.image t ht).area]
  congr 1
  funext u
  change ENNReal.ofReal (_ * _ ^ _ / _) =
    ENNReal.ofReal (Image.eta n g z t * H P.flow t u)
  rw [H_apply P.flow ht,eta_volume P.flow ht (P.support t ht),mul_div_assoc]
  simp only [coeff,vol,P.support t ht,mul_div_assoc]

/-- Lemma 5.2 in the normalization of the evolving support function.
The term involving V₁(K,ΛK) comes from differentiating h^(p-1). -/
theorem lemma_5_2 (ht : 0 < t) :
    HasDerivAt (fun s => vol (L s))
      ((((n:ℝ)+1) / n) * (deriv (Image.eta n g z) t / Image.eta n g z t * vol (L t) +
        (p-1)*Image.eta n g z t*(mix (C t) (L t) - vol (L t)))) t := by
  let F := P.flow
  have hi : ∀ᶠ s in 𝓝 t, 0 ≤ s := Ici_mem_nhds ht
  apply variation_linear (f:=fun s => Image.eta n g z s • H F s)
    (e:=Image.eta n g z t) (e':=deriv (Image.eta n g z) t) (p:=p) (K:=C t)
    (q:=dens n z t) hn (P.image_cont ht)
    (hi.mono fun s hs => (P.image s hs).full)
    (hi.mono fun s hs u => mul_pos (eta_pos F hs) (H_pos F hs u))
    (hi.mono fun _ hs => P.measure hs) (image_deriv F ht)
    (RadiiFlow.Orbit.density_cont (RadiiFlow.Orbit.Model n hn) (z t))
    (WeakMeasure.slice_integral F ht.le (P.support t ht.le))
  intro u
  change deriv (Image.eta n g z) t * H F t u + Image.eta n g z t * H' F t u =
    deriv (Image.eta n g z) t / Image.eta n g z t * (Image.eta n g z t * H F t u) +
    (p-1)*Image.eta n g z t*(dens n z t u - Image.eta n g z t * H F t u)
  rw [H'_apply,← mul_assoc (deriv (Image.eta n g z) t / Image.eta n g z t),
    div_mul_cancel₀ _ (eta_pos F ht.le).ne']
  ring

theorem derivative (hp : p ≠ 1) (ht : 0 < t) :
    HasDerivAt (fun s => logB n p (mass (dω n) g) (vol (C s)) (vol (L s)))
      (((n:ℝ)+1) * Image.eta n g z t * (mix (C t) (L t) / vol (L t) - 1)) t := by
  let _ : Nonempty (Sphere n) := directions_nonempty n
  have I := P.image t ht.le
  exact eq_5_1 hn hp (mass_pos (dω n) P.flow.contφ P.flow.posφ) (eta_pos P.flow ht.le)
    (vol_pos ⟨0,I.inside⟩) (vol_pos I.full) (volume_deriv P.flow P.support ht) (P.lemma_5_2 ht)

theorem ratio_ge (ht : 0 < t) : 1 ≤ mix (C t) (L t) / vol (L t) := by
  have I := P.image t ht.le
  exact (one_le_div (vol_pos I.full)).mpr (I.compare hn P.flow.contφ P.flow.posφ).2

/-- Lemma 5.3. We use both monotone quantities in §8.1. -/
theorem lemma_5_3 (hp : p ≠ 1) :
    MonotoneOn (fun s => A n p (mass (dω n) g) (vol (C s))) (Ioi 0) ∧
    MonotoneOn (fun s => logB n p (mass (dω n) g) (vol (C s)) (vol (L s))) (Ioi 0) := by
  refine ⟨(A_mono P.flow P.support).mono Ioi_subset_Ici_self,?_⟩
  apply monotoneOn_of_deriv_nonneg (convex_Ioi _)
  · exact fun _ ht => (P.derivative hp ht).continuousAt.continuousWithinAt
  · exact fun _ ht => (P.derivative hp (interior_subset ht)).differentiableAt.differentiableWithinAt
  intro t ht
  have ht' : 0 < t := interior_subset ht
  rw [(P.derivative hp ht').deriv]
  exact mul_nonneg (mul_nonneg (by positivity) (eta_pos P.flow ht'.le).le)
    (sub_nonneg.mpr (P.ratio_ge ht'))

end Family

end UnifiedFlow.Image
