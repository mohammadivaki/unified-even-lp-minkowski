module

public import UnifiedFlow.ImageSection
public import UnifiedFlow.WeakRescale

/-! # Lemma 7.7 and (7.1) in the original time variable

In the time variable of the auxiliary flow, the logarithm of the
dilation has derivative η. Returning to the original time gives the
logarithmic derivative of the weighted moment in (7.1).
-/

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

variable {D : Set ℝ} {φ s : Ambient n → ℝ} {d r : ℝ → ℝ}

def logMomentRoot (p : ℝ) (g : Profile n) (h : Profile n) : ℝ :=
  Real.log (moment (dω n) g p h) / p

theorem log_moment_eq (F : RadiiFlow.Orbit.Evolution hn p (restrictSphere φ) z)
    (U : Unscale n p φ s z D d r) (hp : p ≠ 0) (ht : t ∈ D) :
    logMomentRoot p (restrictSphere φ) (stretched d r (supp z) t) =
      Real.log (d (r t)) + Real.log (mass (dω n) (restrictSphere φ)) / p := by
  let _ : Nonempty (Sphere n) := directions_nonempty n
  have hh : ∀ u, 0 < supp z (r t) u := fun u => ((F.motion _ (U.maps ht)).2 u).1
  have hm : moment (dω n) (restrictSphere φ) p (supp z (r t)) =
      mass (dω n) (restrictSphere φ) := F.conserved (U.maps ht)
  unfold logMomentRoot stretched
  rw [moment_mul hh p (U.pos _),hm,
    Real.log_mul (Real.rpow_pos_of_pos (U.pos _) _).ne' (mass_pos (dω n) F.contφ F.posφ).ne',
    Real.log_rpow (U.pos _)]
  field_simp

theorem lemma_7_7 (F : Started hn p φ z) (U : Unscale n p φ s z D d r)
    (hp : p ≠ 0) :
    Tendsto (fun t : D => logMomentRoot p (restrictSphere φ) (stretched d r (supp z) t.val))
      atTop atTop := by
  obtain ⟨m,hm,h⟩ := Started.growth_lower U F
  have hd : Tendsto (fun t : D => d (r t.val)) atTop atTop := by
    refine tendsto_atTop_mono (fun t => ?_)
      (tendsto_atTop_add_const_left _ (d 0) ((WeakRescale.end_time U).atTop_mul_const hm))
    simpa only [mul_comm m] using h (r t.val) (U.maps t.prop)
  simp_rw [fun t : D => log_moment_eq F.evolution U hp t.prop]
  exact tendsto_atTop_add_const_right _ _ (Real.tendsto_log_atTop.comp hd)

/-- The factor on the right of (7.1) is positive. -/
theorem derivative_log_moment (F : RadiiFlow.Orbit.Evolution hn p (restrictSphere φ) z)
    (U : Unscale n p φ s z D d r) (hp : p ≠ 0) (ht : t ∈ interior D) :
    HasDerivAt (fun x => logMomentRoot p (restrictSphere φ) (stretched d r (supp z) x))
      (Image.eta n (restrictSphere φ) z (r t) * (timeRate n p (d (r t)))⁻¹) t := by
  have ht' := interior_subset ht
  have h := ((U.growth _ (U.maps ht')).log (U.pos _).ne').comp t (U.clock t ht')
  refine (h.add_const (Real.log (mass (dω n) (restrictSphere φ)) / p)).congr_of_eventuallyEq
    (Eventually.mono (show ∀ᶠ x in 𝓝 t, x ∈ D from mem_interior_iff_mem_nhds.mp ht)
      (fun x hx => log_moment_eq F U hp hx)) |>.congr_deriv ?_
  rw [mul_div_cancel_left₀ _ (U.pos _).ne']
  rfl

theorem physical_7_1 (P : Family hn p (restrictSphere φ) z C L)
    (U : Unscale n p φ s z D d r) (hp : p ≠ 0) (hp1 : p ≠ 1)
    (ht : t ∈ interior D) (hr : 0 < r t) {ε : ℝ}
    (hε : 1 + ε ≤ mix (C (r t)) (L (r t)) / vol (L (r t))) :
    ((n:ℝ)+1) * ε *
        deriv (fun x => logMomentRoot p (restrictSphere φ) (stretched d r (supp z) x)) t ≤
      deriv (fun x => logB n p (mass (dω n) (restrictSphere φ))
        (vol (C (r x))) (vol (L (r x)))) t := by
  have hb := ((P.derivative hp1 hr).comp t (U.clock t (interior_subset ht))).deriv
  rw [Function.comp_def] at hb
  rw [(derivative_log_moment P.flow U hp ht).deriv, hb]
  have hq : 0 < (timeRate n p (d (r t)))⁻¹ := inv_pos.mpr (Real.rpow_pos_of_pos (U.pos _) _)
  rw [← mul_assoc, mul_right_comm ((n:ℝ)+1) ε]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by linarith : ε ≤ mix (C (r t)) (L (r t)) / vol (L (r t)) - 1)
      (mul_pos (by positivity) (eta_pos P.flow hr.le)).le) hq.le

end UnifiedFlow.Image
