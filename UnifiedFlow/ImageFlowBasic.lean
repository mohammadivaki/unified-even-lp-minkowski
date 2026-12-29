module

public import RadiiFlow.Parabolic

@[expose] public section
noncomputable section

open Set Filter Topology MeasureTheory
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open RadiiFlow RadiiFlow.Parabolic RadiiFlow.Entropy

namespace UnifiedFlow.Image

variable {n : ℕ} {hn : 0 < n} {p a b t : ℝ} {g : Profile n} {z : ℝ → Spherical.Space n}

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 180000

/-- The factor multiplying the curvature image density. -/
def eta (n : ℕ) (g : Profile n) (z : ℝ → Spherical.Space n) (t : ℝ) : ℝ :=
  mixed (dω n) (supp z t) (dens n z t) / mass (dω n) g

variable (F : RadiiFlow.Orbit.Evolution hn p g z)
include F

theorem eta_cont : ContinuousOn (eta n g z) (Ici 0) := by
  let A := RadiiFlow.Orbit.Model n hn
  exact ((RadiiFlow.Orbit.volume_cont A univ).comp F.cont (fun _ _ => mem_univ _)).div_const _

theorem eta_pos (ht : 0 ≤ t) : 0 < eta n g z t := by
  let _ : Nonempty (Sphere n) := directions_nonempty _
  let A := RadiiFlow.Orbit.Model n hn
  exact div_pos (mixed_pos (dω n) (A.S (z t)).continuous (fun u => ((F.motion t ht).2 u).1)
    (RadiiFlow.Orbit.density_cont A (z t)) ((F.motion t ht).1.pos le_rfl))
      (mass_pos (dω n) F.contφ F.posφ)

theorem eta_deriv (ht : 0 < t) :
    HasDerivAt (eta n g z)
      (((n:ℝ)+1) * gap (dω n) g p (supp z t) (dens n z t) / mass (dω n) g / mass (dω n) g) t := by
  have h : HasDerivAt (fun s => -mixed (dω n) (supp z s) (dens n z s))
      (-(((n:ℝ)+1) * gap (dω n) g p (supp z t) (dens n z t) / mass (dω n) g)) t :=
    F.derivative t ht
  simpa only [Pi.neg_def,neg_neg] using! h.neg.div_const (mass (dω n) g)

theorem eta_diff (ht : 0 < t) : DifferentiableAt ℝ (eta n g z) t :=
  (eta_deriv F ht).differentiableAt

theorem eta_mono : MonotoneOn (eta n g z) (Ici 0) := by
  let _ : Nonempty (Sphere n) := directions_nonempty _
  let A := RadiiFlow.Orbit.Model n hn
  apply monotoneOn_of_deriv_nonneg (convex_Ici _) (eta_cont F)
  · rw [interior_Ici]
    exact fun _ ht => (eta_diff F ht).differentiableWithinAt
  rw [interior_Ici]
  intro t ht
  rw [(eta_deriv F ht).deriv]
  have hm := mass_pos (dω n) F.contφ F.posφ
  have hg := gap_nonneg (μ:=dω n) F.contφ F.posφ (A.S (z t)).continuous
    (fun u => ((F.motion t (le_of_lt ht)).2 u).1) (RadiiFlow.Orbit.density_cont A (z t)) p
  exact div_nonneg (div_nonneg (mul_nonneg (by positivity) hg) hm.le) hm.le

end UnifiedFlow.Image
