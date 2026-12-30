module

public import UnifiedFlow.Path

@[expose] public section
noncomputable section
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

open RadiiFlow
namespace UnifiedFlow
open RadiiFlow.Orbit Parabolic
variable {n : ℕ} {p t a : ℝ} {φ h σ : Profile n} {z : ℝ → Spherical.Space n}
    {hn : 0 < n}
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 180000

/-- The nonlocal coefficient in Section 4.2. -/
def multiplier (p : ℝ) (φ h σ : Profile n) :=
  Entropy.energy (dω n) φ p h σ / (((n:ℝ)+1) * ball n)

theorem energy_scaled (ha : 0 < a) (hh : ∀ u, 0 < h u) (φ σ : Profile n) (p : ℝ) :
    Entropy.energy (dω n) φ p (fun u => a * h u) (fun u => a^n * σ u) =
      (a * a ^ n) / Entropy.timeRate n p a * Entropy.energy (dω n) φ p h σ := by
  unfold Entropy.energy
  rw [← integral_const_mul]
  congr 1
  funext u
  have he := Entropy.timeRate_speed ha (hh u) n p (φ u) (σ u)
  have ht : 0 < Entropy.timeRate n p a := Real.rpow_pos_of_pos ha _
  unfold RadiiFlow.speed at he
  field_simp
  linear_combination σ u * he

theorem volume_derivative (F : RadiiFlow.Orbit.Evolution hn p φ z) (ht : 0 < t) :
    HasDerivAt (fun s => RadiiFlow.Orbit.volume (Model n hn) (z s))
      (((n:ℝ)+1) * (Entropy.energy (dω n) φ p (supp z t) (dens n z t) -
        RadiiFlow.eta φ (supp z t) (dens n z t) * RadiiFlow.Orbit.volume (Model n hn) (z t))) t := by
  let : Nonempty (Sphere n) := directions_nonempty _
  have f := Entropy.flow_of_normalized hn le_rfl F.contφ F.posφ F.path F.motion
  have hd := Entropy.sphere_variation hn le_rfl F.path f (fun t h => (F.motion t h).1)
    t (by rwa [interior_Ici,mem_Ioi])
  rw [f.integral_rate (μ := dω n) (show t ∈ Ici 0 from ht.le)] at hd
  exact hd

private theorem scale_derivative {w : ℝ → ℝ} {v e d b : ℝ} (hb : 0 < b) (hd : 0 < d)
    (hw : 0 < w t) (hf : HasDerivAt w (d * (v-e*w t)) t) :
    HasDerivAt (fun s => (b / w s) ^ d⁻¹) ((b / w t) ^ d⁻¹ * (e - v / w t)) t := by
  have hp := div_pos hb hw
  apply (((hasDerivAt_const t b).div hf hw.ne').rpow_const (p := d⁻¹) (Or.inl hp.ne')).congr_deriv
  simp only [Pi.div_apply]
  rw [Real.rpow_sub hp,Real.rpow_one]
  field_simp
  ring

theorem dilation_derivative_of_pos (F : RadiiFlow.Orbit.Evolution hn p φ z)
    (hv₀ : 0 < V (supp z t)) (ht : 0 < t) :
    HasDerivAt (fun s => dilation (supp z s)) (dilation (supp z t) *
      (RadiiFlow.eta φ (supp z t) (dens n z t) - Entropy.energy (dω n) φ p (supp z t)
        (dens n z t) / RadiiFlow.Orbit.volume (Model n hn) (z t))) t := by
  let d := (n:ℝ)+1
  have hd : 0 < d := by unfold d; positivity
  have he (s) (hs : 0 ≤ s) : d * V (supp z s) = RadiiFlow.Orbit.volume (Model n hn) (z s) :=
    integral_volume ⟨z s,rfl⟩ (fun u => ((F.motion s hs).2 u).1) (F.motion s hs).1
  have he' (s) (hs : 0 ≤ s) :
      (d * ball n / RadiiFlow.Orbit.volume (Model n hn) (z s)) ^ d⁻¹ = dilation (supp z s) := by
    rw [← he s hs,mul_div_mul_left _ _ hd.ne']; rfl
  have hv : 0 < RadiiFlow.Orbit.volume (Model n hn) (z t) := by
    rw [← he t ht.le]
    exact mul_pos hd hv₀
  have hg := scale_derivative (mul_pos hd (ball_pos n)) hd hv (volume_derivative F ht)
  rw [he' t ht.le] at hg
  exact hg.congr_of_eventuallyEq ((eventually_ge_nhds ht).mono fun s hs => (he' s hs).symm)

theorem dilation_derivative (F : RadiiFlow.Orbit.Evolution hn p φ z)
    (H : (Model n hn).Bounds (z '' Ici 0)) (ht : 0 < t) :
    HasDerivAt (fun s => dilation (supp z s)) (dilation (supp z t) *
      (RadiiFlow.eta φ (supp z t) (dens n z t) - Entropy.energy (dω n) φ p (supp z t)
        (dens n z t) / RadiiFlow.Orbit.volume (Model n hn) (z t))) t :=
  dilation_derivative_of_pos F (V_pos H (subset_closure ⟨t,ht.le,rfl⟩)) ht

def scaledDensity (z : ℝ → Spherical.Space n) (t : ℝ) (u : Sphere n) :=
  dilation (supp z t) ^ n * dens n z t u

def tilted (z : ℝ → Spherical.Space n) (t : ℝ) (u : Sphere n) :=
  dilation (supp z t) * supp z t u

theorem multiplier_eq_of_pos (F : RadiiFlow.Orbit.Evolution hn p φ z)
    (hv₀ : 0 < V (supp z t)) (ht : 0 ≤ t) :
    Entropy.timeRate n p (dilation (supp z t)) *
        multiplier p φ (tilted z t) (scaledDensity z t) =
      Entropy.energy (dω n) φ p (supp z t) (dens n z t) /
        RadiiFlow.Orbit.volume (Model n hn) (z t) := by
  have hv : 0 < V (supp z t) := hv₀
  have ha := dilation_pos hv
  have hh (u) : 0 < supp z t u := ((F.motion t ht).2 u).1
  have he : ((n:ℝ)+1) * V (supp z t) = RadiiFlow.Orbit.volume (Model n hn) (z t) :=
    integral_volume ⟨z t,rfl⟩ hh (F.motion t ht).1
  have hτ : 0 < Entropy.timeRate n p (dilation (supp z t)) := Real.rpow_pos_of_pos ha _
  unfold multiplier tilted scaledDensity
  rw [energy_scaled ha hh,← he,← dilation_pow hv,pow_succ]
  field_simp

theorem multiplier_eq (F : RadiiFlow.Orbit.Evolution hn p φ z)
    (H : (Model n hn).Bounds (z '' Ici 0)) (ht : 0 ≤ t) :
    Entropy.timeRate n p (dilation (supp z t)) *
        multiplier p φ (tilted z t) (scaledDensity z t) =
      Entropy.energy (dω n) φ p (supp z t) (dens n z t) /
        RadiiFlow.Orbit.volume (Model n hn) (z t) :=
  multiplier_eq_of_pos F (V_pos H (subset_closure ⟨t,ht,rfl⟩)) ht

/-- Volume-normalized equation before the change of time, p. 272. -/
theorem tilted_derivative_of_pos (F : RadiiFlow.Orbit.Evolution hn p φ z)
    (hv₀ : 0 < V (supp z t)) (ht : 0 < t) (u : Sphere n) :
    HasDerivAt (fun s => tilted z s u) (Entropy.timeRate n p (dilation (supp z t)) *
      (RadiiFlow.speed p (φ u) (tilted z t u) (scaledDensity z t u) -
        tilted z t u * multiplier p φ (tilted z t) (scaledDensity z t))) t := by
  have ha := dilation_pos hv₀
  obtain ⟨hp,hs⟩ := (F.motion t ht.le).2 u
  have hd : HasDerivAt (fun r => supp z r u)
      (RadiiFlow.speed p (φ u) (supp z t u) (dens n z t u) -
        supp z t u * RadiiFlow.eta φ (supp z t) (dens n z t)) t :=
    hs.hasDerivAt (Ici_mem_nhds ht)
  apply ((dilation_derivative_of_pos F hv₀ ht).mul hd).congr_deriv
  conv_rhs => rw [mul_sub,mul_left_comm _ (tilted z t u),multiplier_eq_of_pos F hv₀ ht.le]
  have h₁ : Entropy.timeRate n p (dilation (supp z t)) *
      RadiiFlow.speed p (φ u) (tilted z t u) (scaledDensity z t u) =
    dilation (supp z t) * RadiiFlow.speed p (φ u) (supp z t u) (dens n z t u) :=
    Entropy.timeRate_speed ha hp n p (φ u) (dens n z t u)
  rw [h₁,tilted]
  ring

theorem tilted_derivative (F : RadiiFlow.Orbit.Evolution hn p φ z)
    (H : (Model n hn).Bounds (z '' Ici 0)) (ht : 0 < t) (u : Sphere n) :
    HasDerivAt (fun s => tilted z s u) (Entropy.timeRate n p (dilation (supp z t)) *
      (RadiiFlow.speed p (φ u) (tilted z t u) (scaledDensity z t u) -
        tilted z t u * multiplier p φ (tilted z t) (scaledDensity z t))) t :=
  tilted_derivative_of_pos F (V_pos H (subset_closure ⟨t,ht.le,rfl⟩)) ht u

end UnifiedFlow
