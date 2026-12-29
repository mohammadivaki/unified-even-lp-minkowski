module

public import UnifiedFlow.ImageFlow
public import UnifiedFlow.Volume

@[expose] public section
noncomputable section

open Set Filter Topology MeasureTheory
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open RadiiFlow RadiiFlow.Parabolic RadiiFlow.Entropy

namespace UnifiedFlow.Image

variable {n : ℕ} {hn : 0 < n} {p a b t : ℝ} {g : Profile n} {z : ℝ → Spherical.Space n}

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 180000

variable {K : ℝ → ConvexBody (Ambient n)}
    (F : RadiiFlow.Orbit.Evolution hn p g z)
    (hK : ∀ t, 0 ≤ t → ∀ u : Sphere n, (K t).innerSupportFun u.val = supp z t u)
include F hK

/-- Dilation from the auxiliary normalization to the prescribed volume
multiplies the weighted p-th moment by the p-th power of the dilation. -/
theorem normalized_moment (ht : 0 ≤ t) :
    moment (dω n) g p (normalized (Spherical.Space.S n (z t))) =
      (ball n / vol (K t)) ^ (((n:ℝ)+1)⁻¹*p) * mass (dω n) g := by
  let _ : Nonempty (Sphere n) := directions_nonempty _
  have hv : V (supp z t) = vol (K t) := by
    rw [← funext (hK t ht)]
    change volume.real (Convex.wulffShape (fun u : Sphere n => (K t).innerSupportFun u.val)) = _
    rw [Convex.wulffShape_innerSupportFun_eq]
    rfl
  have hm := mass_pos (dω n) F.contφ F.posφ
  have hp : 0 < vol (K t) := by
    rw [volume_eta F ht (hK t ht)]
    exact mul_pos (eta_pos F ht) (div_pos hm (by positivity))
  have hs : ∀ u, 0 < supp z t u := fun u => ((F.motion t ht).2 u).1
  have hc : moment (dω n) g p (supp z t) = mass (dω n) g := F.conserved ht
  change moment (dω n) g p (fun u => dilation (supp z t) * supp z t u) = _
  rw [moment_mul hs p (dilation_pos (hv.symm ▸ hp)),hc,dilation,hv,
    Real.rpow_mul (div_pos (ball_pos n) hp).le]

/-- The middle expression in (8.2). -/
theorem normalized_moment_A (hp : p ≠ 0) (ht : 0 ≤ t) :
    moment (dω n) g p (normalized (Spherical.Space.S n (z t))) =
      (A n p (mass (dω n) g) (vol (K t)) / ball n) ^ (-p / ((n:ℝ)+1)) := by
  let _ : Nonempty (Sphere n) := directions_nonempty _
  have hm := mass_pos (dω n) F.contφ F.posφ
  have hv : 0 < vol (K t) := by
    rw [volume_eta F ht (hK t ht)]
    exact mul_pos (eta_pos F ht) (div_pos hm (by positivity))
  have he : -((n:ℝ)+1) / p * (-p / ((n:ℝ)+1)) = 1 := by field_simp
  rw [normalized_moment F hK ht,A,mul_div_right_comm,
    Real.mul_rpow (div_pos hv (ball_pos n)).le (Real.rpow_pos_of_pos hm _).le,
    ← Real.rpow_mul hm.le,he,Real.rpow_one,neg_div,Real.rpow_neg_eq_inv_rpow,inv_div,
    div_eq_mul_inv p,mul_comm p]

/-- Ivaki (2016), (8.2), with ambient dimension n+1 and volume V(B).
The limiting value is strictly positive. -/
theorem eq_8_2 {v : ℝ} (hV : Tendsto (fun t => vol (K t)) atTop (𝓝 v)) (hv : 0 < v) :
    Tendsto (fun t => moment (dω n) g p (normalized (Spherical.Space.S n (z t))))
      atTop (𝓝 ((ball n / v)^(((n:ℝ)+1)⁻¹*p) * mass (dω n) g)) := by
  have h := (tendsto_const_nhds (x:=ball n)).div hV hv.ne'
  have hl := (h.rpow_const (p:=((n:ℝ)+1)⁻¹*p) (Or.inl (div_pos (ball_pos n) hv).ne')).mul_const
    (mass (dω n) g)
  exact hl.congr' ((eventually_ge_atTop (0:ℝ)).mono fun _ ht => (normalized_moment F hK ht).symm)

end UnifiedFlow.Image
