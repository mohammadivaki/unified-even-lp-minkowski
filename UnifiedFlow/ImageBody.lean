module

public import UnifiedFlow.ImageVariation
public import UnifiedFlow.ImageExistence
public import UnifiedFlow.Moment
public import UnifiedFlow.WeakMeasureLimit

/-! # The curvature image of Ivaki (2016), §3

We place the centroid of the image at the centroid of the original
body. The weighted moment of the support function along the auxiliary
flow equals the mass of the weight. -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow

namespace UnifiedFlow.Image
open RadiiFlow.Entropy

variable {n : ℕ} {p a b c t : ℝ} {hn : 0 < n} {g : Profile n}
    {K J : ConvexBody (Ambient n)} {C L : ℝ → ConvexBody (Ambient n)}
    {z : ℝ → Spherical.Space n}
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 200000

def coeff (g : Profile n) (K : ConvexBody (Ambient n)) : ℝ :=
  ((n:ℝ)+1) * vol K / mass (dω n) g

def supportFn (K : ConvexBody (Ambient n)) (u : Sphere n) : ℝ :=
  K.innerSupportFun u.val

theorem coeff_pos (hg : Continuous g) (hg₀ : ∀ u, 0 < g u)
    (hi : (0 : Ambient n) ∈ interior (K : Set (Ambient n))) :
    0 < coeff g K := by
  let _ : Nonempty (Sphere n) := directions_nonempty n
  exact div_pos (mul_pos (by positivity) (vol_pos ⟨0,hi⟩)) (mass_pos (dω n) hg hg₀)

/-- Equations (3.1) and (3.2) with the normalization of the centroid
specified on p. 2142. -/
structure IsImage (p : ℝ) (g : Profile n) (K J : ConvexBody (Ambient n)) : Prop where
  inside : (0 : Ambient n) ∈ interior (K : Set (Ambient n))
  full : (interior (J : Set (Ambient n))).Nonempty
  cent : center J = center K
  unit : moment (dω n) g p (supportFn K) = mass (dω n) g
  balanced : Centered p g (supportFn K)
  area : ConvexBody.areaMeasure n J = (dω n).withDensity
    (fun u => ENNReal.ofReal (WeakMeasure.rhs p (coeff g K) g K u))

theorem exists_image (hn : 0 < n) (hg : Continuous g) (hg₀ : ∀ u, 0 < g u)
    (hi : (0 : Ambient n) ∈ interior (K : Set (Ambient n)))
    (hm : moment (dω n) g p (supportFn K) = mass (dω n) g)
    (he : Centered p g (supportFn K)) :
    ∃ J, IsImage p g K J := by
  have hh : Continuous (supportFn K) := Convex.continuous_innerSupportFun_sphere K
  have hp (u : Sphere n) : 0 < supportFn K u := (K.innerSupportFun_pos_iff hi).mpr
    (norm_ne_zero_iff.mp (by simp))
  have hv := (centered_iff hg hg₀ hh hp).mp he
  have hu (u : Sphere n) : WeakMeasure.rhs p (coeff g K) g K u • u.val =
      coeff g K • ((1 / (g u * supportFn K u ^ (1-p))) • u.val) := by
    rw [smul_smul,show 1-p = -(p-1) by ring,Real.rpow_neg (hp u).le]
    simp [WeakMeasure.rhs,supportFn,div_eq_mul_inv,mul_assoc]
  have hz : (∫ u : Sphere n, WeakMeasure.rhs p (coeff g K) g K u • u.val ∂dω n) = 0 := by
    simp_rw [hu]
    rw [integral_smul,hv,smul_zero]
  obtain ⟨J,hJ,harea,hc⟩ := exists_body hn (WeakMeasure.rhs_cont hi hg hg₀)
    (WeakMeasure.rhs_pos hi hg₀ (coeff_pos hg hg₀ hi)) hz (center K)
  exact ⟨J,hi,hJ,hc,hm,he,harea⟩

namespace IsImage

/-- Remark 3.6. Integrating the support function of K against the
area measure of its curvature image gives V₁(ΛK,K) = V(K). -/
theorem reversed (hg : Continuous g) (hg₀ : ∀ u, 0 < g u) (I : IsImage p g K J) :
    mix J K = vol K := by
  let _ : Nonempty (Sphere n) := directions_nonempty n
  let f : C(Sphere n,ℝ) := ⟨WeakMeasure.rhs p (coeff g K) g K,WeakMeasure.rhs_cont I.inside hg hg₀⟩
  have hp (u : Sphere n) : 0 < f u := WeakMeasure.rhs_pos I.inside hg₀
    (coeff_pos hg hg₀ I.inside) u
  rw [mix_integral K hp I.area]
  have he (u : Sphere n) : K.innerSupportFun u.val * f u =
      coeff g K * (supportFn K u ^ p / g u) := by
    have hu : 0 < K.innerSupportFun u.val := (K.innerSupportFun_pos_iff I.inside).mpr
      (norm_ne_zero_iff.mp (by simp))
    change K.innerSupportFun u.val * (coeff g K * K.innerSupportFun u.val ^ (p-1) / g u) =
      coeff g K * (K.innerSupportFun u.val ^ p / g u)
    rw [Real.rpow_sub hu,Real.rpow_one]
    field_simp [hu.ne', (hg₀ u).ne']
  simp_rw [he]
  rw [integral_const_mul,← moment,I.unit,coeff]
  have hm := mass_pos (dω n) hg hg₀
  field_simp

theorem compare (hn : 0 < n) (hg : Continuous g) (hg₀ : ∀ u, 0 < g u)
    (I : IsImage p g K J) : vol J ≤ vol K ∧ vol J ≤ mix K J :=
  compare_mix hn I.full ⟨0,I.inside⟩ (I.reversed hg hg₀)

theorem fixed_of_volume (hn : 0 < n) (hg : Continuous g) (hg₀ : ∀ u, 0 < g u)
    (I : IsImage p g K J) (hv : vol J = vol K) : K = J := by
  obtain ⟨x,hx⟩ := translate_of_eq hn I.full ⟨0,I.inside⟩ hv
    ((I.reversed hg hg₀).trans hv.symm)
  have hc := I.cent
  rw [hx,center_translate I.full] at hc
  have hx₀ : x = 0 := by
    exact add_left_cancel (hc.symm.trans (add_zero _).symm)
  rw [hx,hx₀,zero_vadd]

theorem fixed_of_mix (hn : 0 < n) (hg : Continuous g) (hg₀ : ∀ u, 0 < g u)
    (I : IsImage p g K J) (he : mix K J = vol J) : K = J :=
  I.fixed_of_volume hn hg hg₀ (equal_vol hn I.full ⟨0,I.inside⟩ (I.reversed hg hg₀) he)

end IsImage

end UnifiedFlow.Image
