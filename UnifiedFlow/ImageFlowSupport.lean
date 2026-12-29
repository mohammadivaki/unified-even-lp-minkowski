module

public import UnifiedFlow.ImageFlowBasic
public import UnifiedFlow.ImageFlowDifferential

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

/-- The density of the area measure of the curvature image divided by η.
Only nonnegative times are used. -/
def H (t : ℝ) : C(Sphere n,ℝ) :=
  if ht : 0 ≤ t then
    ⟨fun u => supp z t u ^ (p-1) / g u,
      (((Spherical.Space.S n (z t)).continuous.rpow_const
        (fun u => Or.inl ((F.motion t ht).2 u).1.ne')).div F.contφ
          (fun u => (F.posφ u).ne'))⟩
  else 0

theorem H_apply (ht : 0 ≤ t) (u : Sphere n) : H F t u = supp z t u ^ (p-1) / g u := by
  rw [H,dite_eq_left ht]
  rfl

theorem H_pos (ht : 0 ≤ t) (u : Sphere n) : 0 < H F t u := by
  rw [H_apply F ht]
  exact div_pos (Real.rpow_pos_of_pos ((F.motion t ht).2 u).1 _) (F.posφ u)

def H' (t : ℝ) : C(Sphere n,ℝ) :=
  (p-1) • (⟨dens n z t,RadiiFlow.Orbit.density_cont (RadiiFlow.Orbit.Model n hn) (z t)⟩ -
    eta n g z t • H F t)

theorem H'_apply (t : ℝ) (u : Sphere n) :
    H' F t u = (p-1) * (dens n z t u - eta n g z t * H F t u) := rfl

theorem H_cont : ContinuousOn (H F) (Ici 0) := by
  have hc := (flow_of_normalized hn F.dim F.contφ F.posφ F.path F.motion).conth
  apply ContinuousMap.continuousOn_of_continuousOn_uncurry
  apply ((hc.rpow_const (p:=p-1) (fun x hx => Or.inl ((F.motion x.1 hx.1).2 x.2).1.ne')).div
    (F.contφ.comp continuous_snd).continuousOn (fun x _ => (F.posφ x.2).ne')).congr
  exact fun x hx => H_apply F hx.1 x.2

theorem H'_cont : ContinuousOn (H' F) (Ici 0) := by
  let S : ℝ → C(Sphere n,ℝ) := fun s =>
    ⟨dens n z s,RadiiFlow.Orbit.density_cont (RadiiFlow.Orbit.Model n hn) (z s)⟩
  have hc : ContinuousOn S (Ici 0) :=
    ContinuousMap.continuousOn_of_continuousOn_uncurry S
      (flow_of_normalized hn F.dim F.contφ F.posφ F.path F.motion).contσ
  exact (continuousOn_const (c:=p-1)).smul (hc.sub ((eta_cont F).smul (H_cont F)))

private theorem rate_identity {h q : ℝ} (hh : 0 < h) (hq : 0 < q) (w d p : ℝ) :
    ((q * h ^ (2-p) * w - h * d) * (p-1) * h ^ (p-1-1)) / q =
      (p-1) * (w - d * (h ^ (p-1) / q)) := by
  have h₁ : h ^ (2-p) * h ^ (p-1-1) = 1 := by
    rw [← Real.rpow_add hh,show 2-p+(p-1-1) = 0 by ring,Real.rpow_zero]
  have h₂ : h * h ^ (p-1-1) = h ^ (p-1) := by
    rw [mul_comm,← Real.rpow_add_one hh.ne' (p-1-1),sub_add_cancel]
  calc
    _ = ((q * (h ^ (2-p) * h ^ (p-1-1)) * w - d * (h * h ^ (p-1-1))) * (p-1)) / q := by ring
    _ = _ := by rw [h₁,h₂]; field_simp

theorem H_deriv_apply (ht : 0 < t) (u : Sphere n) :
    HasDerivAt (fun s => H F s u) (H' F t u) t := by
  have he := ((F.motion t ht.le).2 u).2.hasDerivAt (Ici_mem_nhds ht)
  have hp := ((F.motion t ht.le).2 u).1
  have hd := (he.rpow_const (p:=p-1) (Or.inl hp.ne')).div_const (g u)
  refine HasDerivAt.congr_of_eventuallyEq (hd.congr_deriv ?_) ?_
  · rw [H'_apply,H_apply F ht.le]
    exact rate_identity hp (F.posφ u) (dens n z t u) (eta n g z t) p
  · filter_upwards [Ici_mem_nhds ht] with r hr
    exact H_apply F hr u

/-- Ivaki, §8.1. Differentiate the density in the uniform norm before
pairing it with the support function of the curvature image. -/
theorem H_deriv (ht : 0 < t) : HasDerivAt (H F) (H' F t) t :=
  derivative_uniform ht (H'_cont F) (fun _ hs => H_deriv_apply F hs)

theorem image_deriv (ht : 0 < t) :
    HasDerivAt (fun s => eta n g z s • H F s)
      (deriv (eta n g z) t • H F t + eta n g z t • H' F t) t := by
  exact ((eta_diff F ht).hasDerivAt.smul (H_deriv F ht)).congr_deriv (add_comm _ _)

theorem H_moment (ht : 0 ≤ t) :
    (∫ u, supp z t u * H F t u ∂dω n) = mass (dω n) g := by
  rw [← F.conserved ht]
  apply integral_congr_ae
  filter_upwards with u
  have hp : 0 < supp z t u := ((F.motion t ht).2 u).1
  change supp z t u * H F t u = supp z t u ^ p / g u
  rw [H_apply F ht,← mul_div_assoc,Real.rpow_sub_one hp.ne',mul_div_cancel₀ _ hp.ne']

end UnifiedFlow.Image
