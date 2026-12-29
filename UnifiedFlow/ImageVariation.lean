module

public import UnifiedFlow.ImageMixed
public import UnifiedFlow.ImageVariationDensity
import UnifiedFlow.WeakMeasureLimit

/-! # The first variation in Ivaki (2016), Lemma 5.2

In ambient dimension n+1 the factor in front of the integral is 1/n.
The two Minkowski inequalities justify differentiating the volume
without assuming a time derivative for the support of the image.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory ConvexBody
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow

namespace UnifiedFlow.Image

variable {n : ℕ} {K L : ConvexBody (Ambient n)}

theorem mix_integral {g : C(Sphere n,ℝ)} (L : ConvexBody (Ambient n))
    (hg : ∀ u, 0 < g u)
    (ha : areaMeasure n K = (dω n).withDensity (fun u => ENNReal.ofReal (g u))) :
    mix K L = (∫ u : Sphere n, L.innerSupportFun u.val * g u ∂dω n) / ((n:ℝ)+1) := by
  rw [mix,ha,integral_withDensity_eq_integral_toReal_smul g.continuous.measurable.ennreal_ofReal
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (hg u).le,smul_eq_mul,mul_comm]

/-- First variation of volume in terms of the derivative of the area density. -/
theorem variation {J : ℝ → ConvexBody (Ambient n)} {t : ℝ}
    {f : ℝ → C(Sphere n,ℝ)} {f' : C(Sphere n,ℝ)}
    (hn : 0 < n) (hJ : ContinuousAt J t)
    (hi : ∀ᶠ s in 𝓝 t, (interior (J s : Set (Ambient n))).Nonempty)
    (hp : ∀ᶠ s in 𝓝 t, ∀ u, 0 < f s u)
    (harea : ∀ᶠ s in 𝓝 t, areaMeasure n (J s) =
      (dω n).withDensity (fun u => ENNReal.ofReal (f s u)))
    (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s => vol (J s))
      ((∫ u : Sphere n, (J t).innerSupportFun u.val * f' u ∂dω n) / (n:ℝ)) t := by
  refine derivative_of_density (dω n) hn
    (h:=fun L : ConvexBody (Ambient n) => fun u : Sphere n => L.innerSupportFun u.val)
    WeakMeasure.support_continuous (V:=vol) (M:=mix) continuous_mix mix_self
    (minkowski hn) hJ (vol_pos hi.self_of_nhds) ?_ hf
  filter_upwards [hp,harea] with s h₁ h₂
  exact fun L => mix_integral L h₁ h₂

/-- Ivaki (2016), Lemma 5.2, in the time variable with fixed weighted
moment. Here e is the multiplier of the curvature image and q is the
curvature function of K. -/
theorem variation_linear {J : ℝ → ConvexBody (Ambient n)} {t e e' p : ℝ}
    {f : ℝ → C(Sphere n,ℝ)} {f' : C(Sphere n,ℝ)} {q : Sphere n → ℝ}
    (hn : 0 < n) (hJ : ContinuousAt J t)
    (hi : ∀ᶠ s in 𝓝 t, (interior (J s : Set (Ambient n))).Nonempty)
    (hp : ∀ᶠ s in 𝓝 t, ∀ u, 0 < f s u)
    (harea : ∀ᶠ s in 𝓝 t, areaMeasure n (J s) =
      (dω n).withDensity (fun u => ENNReal.ofReal (f s u)))
    (hf : HasDerivAt f f' t) (hq : Continuous q)
    (hK : ∀ g : C(Sphere n,ℝ),
      (∫ u, g u ∂areaMeasure n K) = ∫ u, g u * q u ∂dω n)
    (hd : ∀ u, f' u = e' / e * f t u + (p-1)*e*(q u - f t u)) :
    HasDerivAt (fun s => vol (J s))
      ((((n:ℝ)+1) / n) * (e' / e * vol (J t) + (p-1)*e*(mix K (J t) - vol (J t)))) t := by
  apply (variation hn hJ hi hp harea hf).congr_deriv
  have hc := Convex.continuous_innerSupportFun_sphere (J t)
  have he : mix K (J t) =
      (∫ u : Sphere n, (J t).innerSupportFun u.val * q u ∂dω n) / ((n:ℝ)+1) :=
    congrArg (· / ((n:ℝ)+1)) (hK ⟨_,hc⟩)
  rw [← mix_self (J t),mix_integral (J t) hp.self_of_nhds harea.self_of_nhds,he]
  exact density_linear (dω n) n hc hq (f t).continuous hd

end UnifiedFlow.Image
