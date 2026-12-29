module

public import UnifiedFlow.ImageFlowSupport
public import UnifiedFlow.WeakMeasure
public import UnifiedFlow.ImageMixed
public import UnifiedFlow.ImageFunctional
public import RadiiFlow.EntropyComparison

@[expose] public section
noncomputable section

open Set Filter Topology MeasureTheory
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open RadiiFlow RadiiFlow.Parabolic RadiiFlow.Entropy

namespace UnifiedFlow.Image

variable {n : ℕ} {hn : 0 < n} {p a b t : ℝ} {g : Profile n} {z : ℝ → Spherical.Space n}

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 180000

variable (F : RadiiFlow.Orbit.Evolution hn p g z)
include F

/-- On a smooth slice the mixed integral is (n+1) times its enclosed volume. -/
theorem mixed_volume (ht : 0 ≤ t) {K : ConvexBody (Ambient n)}
    (hK : ∀ u : Sphere n, K.innerSupportFun u.val = supp z t u) :
    mixed (dω n) (supp z t) (dens n z t) = ((n:ℝ)+1) * volume.real (K : Set (Ambient n)) := by
  let f : C(Sphere n,ℝ) := ⟨_,Convex.continuous_innerSupportFun_sphere K⟩
  have he := WeakMeasure.slice_integral F ht hK f
  change (∫ u : Sphere n, K.innerSupportFun u.val ∂ConvexBody.areaMeasure n K) =
    ∫ u : Sphere n, K.innerSupportFun u.val * dens n z t u ∂dω n at he
  have hy : (fun u : Sphere n => K.innerSupportFun u.val * dens n z t u) =
      fun u => supp z t u * dens n z t u := by funext u; rw [hK]
  rw [hy] at he
  change (∫ u, supp z t u * dens n z t u ∂dω n) = ((n:ℝ)+1) * vol K
  rw [← mix_self,mix,he,mul_div_cancel₀ _ (by positivity)]

theorem eta_volume (ht : 0 ≤ t) {K : ConvexBody (Ambient n)}
    (hK : ∀ u : Sphere n, K.innerSupportFun u.val = supp z t u) :
    eta n g z t = ((n:ℝ)+1) * volume.real (K : Set (Ambient n)) / mass (dω n) g := by
  rw [eta,mixed_volume F ht hK]

theorem eta_upper (ha : 0 < a) (hh : ∀ t, 0 ≤ t → ∀ u, supp z t u ∈ Icc a b) :
    ∃ U > 0, ∀ t, 0 ≤ t → eta n g z t ≤ U := by
  let U := b^(n+1) * ((dω n).real univ / mass (dω n) g)
  have he (t) (ht : 0 ≤ t) : eta n g z t ≤ U :=
    (eta_comparison le_rfl F.contφ F.posφ ⟨z t,rfl⟩ (F.motion t ht).1 ha (hh t ht)).2
  exact ⟨U,(eta_pos F le_rfl).trans_le (he 0 le_rfl),he⟩

theorem volume_eta (ht : 0 ≤ t) {K : ConvexBody (Ambient n)}
    (hK : ∀ u : Sphere n, K.innerSupportFun u.val = supp z t u) :
    vol K = eta n g z t * (mass (dω n) g / ((n:ℝ)+1)) := by
  let _ : Nonempty (Sphere n) := directions_nonempty _
  have hm := mass_pos (dω n) F.contφ F.posφ
  rw [eta_volume F ht hK,vol]
  field_simp

variable {K : ℝ → ConvexBody (Ambient n)}
    (hK : ∀ t, 0 ≤ t → ∀ u : Sphere n, (K t).innerSupportFun u.val = supp z t u)
include hK

theorem volume_deriv (ht : 0 < t) :
    HasDerivAt (fun s => vol (K s)) (deriv (eta n g z) t / eta n g z t * vol (K t)) t := by
  have hd := (eta_diff F ht).hasDerivAt.mul_const (mass (dω n) g / ((n:ℝ)+1))
  refine HasDerivAt.congr_of_eventuallyEq (hd.congr_deriv ?_) ?_
  · rw [volume_eta F ht.le (hK t ht.le),← mul_assoc,div_mul_cancel₀ _ (eta_pos F ht.le).ne']
  · filter_upwards [Ici_mem_nhds ht] with r hr
    exact volume_eta F hr (hK r hr)

/-- Since the weighted moment is constant, A is proportional to the
mixed integral on the normalized orbit. -/
theorem A_mono : MonotoneOn (fun s => A n p (mass (dω n) g) (vol (K s))) (Ici 0) := by
  let _ : Nonempty (Sphere n) := directions_nonempty _
  have hm := mass_pos (dω n) F.contφ F.posφ
  intro t ht s hs hts
  simp only [A,volume_eta F ht (hK t ht),volume_eta F hs (hK s hs)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (eta_mono F ht hs hts) (by positivity))
    (Real.rpow_pos_of_pos hm _).le

end UnifiedFlow.Image
