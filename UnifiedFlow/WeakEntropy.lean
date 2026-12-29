module

public import UnifiedFlow.WeakEntropyCauchy
public import UnifiedFlow.WeakEntropyTimes

@[expose] public section
noncomputable section
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open Set Filter Topology MeasureTheory
open RadiiFlow RadiiFlow.Parabolic RadiiFlow.Entropy
namespace UnifiedFlow.WeakEntropy
variable {n : ℕ} {p a b : ℝ} {φ : Profile n} {z : ℝ → Spherical.Space n}
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 180000

theorem tendsto_tests {hn : 0 < n} (F : RadiiFlow.Orbit.Evolution hn p φ z)
    (ha : 0 < a) (hh : ∀ t, 0 ≤ t → ∀ u, supp z t u ∈ Icc a b)
    {c : ℝ} {t : ℕ → ℝ} (ht₀ : ∀ i, 0 < t i)
    (hv : Tendsto (fun i => mixed (dω n) (supp z (t i)) (dens n z (t i)))
        atTop (𝓝 (c * mass (dω n) φ)))
    (hg : Tendsto (fun i => gap (dω n) φ p (supp z (t i)) (dens n z (t i))) atTop (𝓝 0)) :
    ∀ f : C(Sphere n,ℝ), Tendsto (fun i =>
        (∫ u, f u * dens n z (t i) u ∂dω n) -
          ∫ u, f u * (c * supp z (t i) u ^ (p-1) / φ u) ∂dω n) atTop (𝓝 0) := by
  let _ : Nonempty (Sphere n) := directions_nonempty _
  intro f
  let H := fun i => supp z (t i)
  let S := fun i => dens n z (t i)
  let R := fun i => (∫ u, f u * S i u ∂dω n) -
    ∫ u, f u * (c * H i u ^ (p-1) / φ u) ∂dω n
  let A := RadiiFlow.Orbit.Model n hn
  have hm := mass_pos (dω n) F.contφ F.posφ
  have hlim : Tendsto (fun i => (1 + ‖f‖ / a)^2 *
      (gap (dω n) φ p (H i) (S i) + (mixed (dω n) (H i) (S i) - c * mass (dω n) φ)^2))
      atTop (𝓝 0) := by
    have h := (hg.add ((hv.sub_const (c * mass (dω n) φ)).pow 2)).const_mul ((1 + ‖f‖ / a)^2)
    simpa only [sub_self,zero_pow (by decide : 2 ≠ 0),add_zero,mul_zero] using h
  have hs : Tendsto (fun i => R i ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun i => sq_nonneg _) (fun i => ?_) hlim
    exact residual_sq F.contφ F.posφ (A.S (z (t i))).continuous ha
      (fun u => (hh _ (ht₀ i).le u).1) (RadiiFlow.Orbit.density_cont A (z (t i)))
      (F.conserved (ht₀ i).le) hm f c
  change Tendsto R atTop (𝓝 0)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [Real.sqrt_sq_eq_abs,Real.norm_eq_abs,Real.sqrt_zero] using hs.sqrt

/-- Section 4.1. Along one sequence of times the stationary equation
holds in the limit against every continuous test function. In particular,
the choice of the sequence is independent of the test function. -/
theorem sequence (hn : 0 < n) (F : RadiiFlow.Orbit.Evolution hn p φ z)
    {a b : ℝ} (ha : 0 < a) (hh : ∀ t, 0 ≤ t → ∀ u, supp z t u ∈ Icc a b) :
    ∃ (c : ℝ) (t : ℕ → ℝ), 0 < c ∧ StrictMono t ∧ (∀ i, 0 < t i) ∧
      Tendsto t atTop atTop ∧ ∀ f : C(Sphere n,ℝ), Tendsto (fun i =>
        (∫ u, f u * dens n z (t i) u ∂dω n) -
          ∫ u, f u * (c * supp z (t i) u ^ (p-1) / φ u) ∂dω n) atTop (𝓝 0) := by
  obtain ⟨c,t,hc,ht,ht₀,ht',hv,hg⟩ := dissipation_times hn F ha hh
  exact ⟨c,t,hc,ht,ht₀,ht',tendsto_tests F ha hh ht₀ hv hg⟩

end UnifiedFlow.WeakEntropy
