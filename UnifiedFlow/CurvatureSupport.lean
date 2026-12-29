module

public import UnifiedFlow.CurvatureDiffusion

/-! # The last identity of Lemma 5 -/

@[expose] public section
noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open RadiiFlow RadiiFlow.Motion RadiiFlow.Parabolic RadiiFlow.EvolutionTensor
open Spherical.Newton Homotopy LabelFlow Spherical.Space Continuation

namespace UnifiedFlow.Material

variable {n : ℕ} {B : Body n} {u : Directions n} {p : ℝ} {f : Spherical.Space n}
    {D : Set ℝ} {t : ℝ} {Y : ℝ → Surface n}
    {ν : ℝ → Sphere n → Sphere n} {s : ℝ → Ambient n → ℝ}

open GRW Pinching Estimates Estimates.Least RadiiFlow.Gauss GuanMa GuanMa.Parallel

variable (B u p f) (i j : Fin n) (g : Ambient n → ℝ)

def sphericalSupport (x : Ambient n) := B.s (Continuation.unit x)

theorem support_c : ContDiffAt ℝ ∞ (sphericalSupport B) u.val := by
  have hc : ContDiffAt ℝ ∞ B.s (Continuation.unit u.val) := by
    rw [show Continuation.unit u.val = u.val by simp [Continuation.unit]]
    exact B.smooth u
  exact hc.comp _ (unit_smooth (unit_ne u))

theorem support_germ (h : Hom B.s) :
    B.s =ᶠ[𝓝 u.val] fun x => ‖x‖ * sphericalSupport B x := by
  filter_upwards [regular_near u] with x hx
  rw [sphericalSupport,← h.hom _ (norm_nonneg x),Continuation.unit,smul_smul,
    mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx.1),one_smul]

theorem d_support (h : Hom B.s) :
    d (sphericalSupport B) u.val (direction B u i) =
      d B.s u.val (direction B u i) := by
  have he := d_mul (direction B u i) ((norm_c u).differentiableAt (by simp))
    ((support_c B u).differentiableAt (by simp))
  rw [d_norm,norm_eq_of_mem_sphere,zero_mul,zero_add,one_mul] at he
  rw [← he,d,← (support_germ B u h).fderiv_eq]
  rfl

theorem dd_support (h : Hom B.s) :
    dd (sphericalSupport B) u.val (direction B u i) (direction B u j) =
      diag (B.radii u) i j - δ i j * B.s u.val := by
  have he := dd_mul (direction B u i) (direction B u j) (norm_c u) (support_c B u)
  rw [← dd_congr _ _ (support_germ B u h),dd_norm,d_norm,d_norm,norm_eq_of_mem_sphere,
    show sphericalSupport B u.val = B.s u.val by simp [sphericalSupport,Continuation.unit],
    zero_mul,zero_mul,zero_add,add_zero,one_mul] at he
  have ht := H_initial B u i j h
  rw [EvolutionTensor.H,he] at ht
  exact eq_sub_of_add_eq' ht

theorem normalLap_support (h : Hom B.s) (hs : B.Strict) :
    normalLap B u (sphericalSupport B) = (n:ℝ) - B.s u.val * GRW.trace B u := by
  have he (i) : κ B u i * dd (sphericalSupport B) u.val (direction B u i)
      (direction B u i) = 1 - B.s u.val * κ B u i := by
    rw [dd_support B u i i h]
    simp [κ,diag,δ,sub_mul,(hs u i).ne',mul_comm]
  simp [normalLap,he,Finset.sum_sub_distrib,← Finset.mul_sum,GRW.trace]

theorem support_evolution (h : Hom B.s) (hs : B.Strict) :
    supportDot B u p f =
      diffusion B u p f (sphericalSupport B) + B.s u.val * zeroOrder B u p f -
      ((n:ℝ)-1) * speedAt B u p f - (K B u)⁻¹ * firstOrder B u p f B.s := by
  rw [supportDot,diffusion_eq B u p f _ h hs,normalLap_support B u h hs,zero_eq B u p f h hs,
    sigma_K B u h]
  simp only [drift,firstOrder,d_support B u _ h]
  ring

theorem Data.inner_gradient {B s u p f} (H : Data D p f Y ν s t B) (y : Sphere n)
    (hu : ν t y = u) (g : Ambient n → ℝ) :
    ⟪Y t y,gradM B u g⟫ =
      ∑ a, κ B u a * d g u.val (direction B u a) * d B.s u.val (direction B u a) := by
  rw [H.position y,hu,gradM,inner_sum]
  exact Finset.sum_congr rfl fun a _ => by
    rw [real_inner_smul_right,G_component,H.graph]

theorem Data.expanded_support {B s p f} [Nonempty (Fin n)]
    (H : Data D p f Y ν s t B) (y : Sphere n) :
    let v := ν t y
    HasDerivWithinAt (fun r => Motion.support Y r (ν r y))
      (diffusion B v p f (sphericalSupport B) + Motion.support Y t v * zeroOrder B v p f -
        ((n:ℝ)-1) * (Θ B p f v.val / K B v) -
        (K B v)⁻¹ * ⟪Y t y,gradM B v (Θ B p f)⟫) D t := by
  dsimp only
  apply (H.support_time y).congr_deriv
  rw [support_evolution B _ p f H.hom H.strict,Material.speed_eq B _ p f H.hom,
    H.inner_gradient y rfl,← H.values t H.atTime,← H.graph]
  rfl

end UnifiedFlow.Material
