module

public import RadiiFlow.MaximalMotion
public import RadiiFlow.EntropyEta

@[expose] public section
noncomputable section
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

open RadiiFlow
namespace UnifiedFlow
open LabelFlow Continuation Spherical.Newton Parabolic
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1200000
variable {n k : ℕ} {p T : ℝ} {φ : Ambient n → ℝ} {s : Ambient n → ℝ}
  {z : ℝ → Spherical.Space n}
variable {hk : 0 < k} {D : Set ℝ} {a r : ℝ → ℝ}
variable {H S : ℝ → Profile n}

theorem eta_bound (F : NormalizedSolution hk p φ s z) :
    ∃ m : ℝ, 0 < m ∧ ∀ t, 0 ≤ t →
      m ≤ RadiiFlow.eta (restrictSphere φ) (supp z t) (dens k z t) := by
  let : Nonempty (Sphere n) := directions_nonempty _
  have E := F.evolution
  have H := Entropy.flow_of_normalized hk E.dim E.contφ E.posφ E.path E.motion
  have h₀ : (0:ℝ) ∈ Ici (0:ℝ) := le_rfl
  refine ⟨_,?_,fun t ht => Entropy.initial_eta_le hk E.dim E.contφ E.posφ
    (convex_Ici _) h₀ E.path E.motion E.init ht ht⟩
  exact div_pos (Entropy.mixed_pos (dω n) (Entropy.slice_cont H.conth h₀) (H.posh _ h₀)
    (Entropy.slice_cont H.contσ h₀) ((E.motion 0 h₀).1.pos E.dim))
    (Entropy.mass_pos (dω n) E.contφ E.posφ)

namespace Time
variable (U : Unscale k p φ s z D a r)
include U

theorem growth_lower (F : NormalizedSolution hk p φ s z) :
    ∃ c : ℝ, 0 < c ∧ ∀ t, 0 ≤ t → a 0 + c*t ≤ a t := by
  obtain ⟨m,h₀,he⟩ := eta_bound F
  have hd : DifferentiableOn ℝ a (interior (Ici 0)) :=
    fun t ht => (U.growth t (interior_subset ht)).differentiableAt.differentiableWithinAt
  have h (t) (ht : t ∈ interior (Ici (0:ℝ))) : a t * m ≤ deriv a t := by
    have hh := interior_subset ht
    rw [(U.growth _ hh).deriv]
    exact mul_le_mul_of_nonneg_left (he t hh) (U.pos t).le
  have hm := monotoneOn_of_deriv_nonneg (convex_Ici _) U.cont hd
    (fun t ht => (mul_pos (U.pos t) h₀).le.trans (h t ht))
  refine ⟨a 0 * m,mul_pos (U.pos _) h₀,fun t ht => ?_⟩
  have hx := (convex_Ici (0:ℝ)).mul_sub_le_image_sub_of_le_deriv U.cont hd
    (C := a 0*m) (fun u hu => (mul_le_mul_of_nonneg_right
      (hm le_rfl (interior_subset hu) (interior_subset hu)) h₀.le).trans (h u hu)) 0 le_rfl t ht ht
  linarith

theorem unbounded (F : NormalizedSolution hk p φ s z) :
    ∀ M : ℝ, ∃ t ∈ D, ∀ u, M < stretched a r (supp z) t u := by
  obtain ⟨c,hc,h⟩ := growth_lower U F
  obtain ⟨H⟩ := F.estimates
  intro M
  have h₀ := H.ha
  obtain ⟨τ,hτ,ht⟩ := exists_gt (max (0:ℝ) (M / H.a / c)) |>.imp fun τ h => max_lt_iff.mp h
  have hτ' : τ ∈ r '' D := by rw [U.range]; exact hτ.le
  obtain ⟨t,ht',rfl⟩ := hτ'
  refine ⟨t,ht',fun u => ?_⟩
  have hm := (div_lt_iff₀ h₀).mp ((div_lt_iff₀ hc).mp ht)
  have he : r t*c ≤ a (r t) := by linarith [h _ hτ.le,U.pos 0]
  exact hm.trans_le (mul_le_mul he (H.lower (z (r t)) ⟨r t,hτ.le,rfl⟩ u)
    h₀.le (U.pos _).le)

/-- Below the critical exponent the inverse clock cannot exist on the
entire positive time axis. -/
theorem finite (F : NormalizedSolution hk p φ s z) (hp : p < (k : ℝ) + 1) :
    ∃ T : ℝ, 0 < T ∧ D = Ico 0 T := by
  rcases U.domain with he | h
  · subst D
    exfalso
    obtain ⟨m,hm,he⟩ := eta_bound F
    let q := -(1+(k:ℝ)-p)
    have hq : q < 0 := by unfold q; linarith
    let y (t : ℝ) := a (r t) ^ q
    have hy (t) (ht : 0 ≤ t) : HasDerivAt y (q *
        RadiiFlow.eta (restrictSphere φ) (supp z (r t)) (dens k z (r t))) t := by
      have h := U.pos (r t)
      apply (((U.growth _ (U.maps ht)).comp t (U.clock t ht)).rpow_const
        (p := q) (Or.inl h.ne')).congr_deriv
      change a (r t) * _ * (a (r t) ^ q)⁻¹ * q * a (r t) ^ (q - 1) = _
      rw [Real.rpow_sub h,Real.rpow_one]
      have h' := Real.rpow_pos_of_pos h q
      field_simp
    have hc : ContinuousOn y (Ici 0) := fun t ht => (hy t ht).continuousAt.continuousWithinAt
    have hd : DifferentiableOn ℝ y (interior (Ici 0)) := fun t ht =>
      (hy t (interior_subset ht)).differentiableAt.differentiableWithinAt
    have hb (t) (ht : t ∈ interior (Ici (0:ℝ))) : deriv y t ≤ q*m := by
      rw [(hy t (interior_subset ht)).deriv]
      exact mul_le_mul_of_nonpos_left (he _ (U.maps (interior_subset ht))) hq.le
    have hm' : 0 < -(q*m) := neg_pos.mpr (mul_neg_of_neg_of_pos hq hm)
    obtain ⟨t,ht,ht'⟩ := exists_gt (max (0:ℝ) (y 0 / -(q*m))) |>.imp fun t h => max_lt_iff.mp h
    have hv := (convex_Ici _).image_sub_le_mul_sub_of_deriv_le hc hd hb 0 le_rfl t ht.le ht.le
    have hp' : 0 < y t := Real.rpow_pos_of_pos (U.pos _) _
    linarith [(div_lt_iff₀ hm').mp ht']
  · exact h

end Time

open Motion Orbit
variable {Z : Surface n}
theorem motion (F : NormalizedSolution hk p φ s z)
    (hφ : Newton.Smooth φ) (hs : Newton.Smooth s) (hpos : ∀ u : Sphere n, 0 < s u.val)
    (hZ : InitialHypersurface Z) (hi : restrictSphere s = Embedding.support Z) :
    ∃ D X ν, MaximalMotion k p (restrictSphere φ) Z D X ν ∧
      ∃ a r, Unscale k p φ s z D a r ∧
        ∀ t ∈ D, Motion.support X t = stretched a r (supp z) t := by
  obtain ⟨D,a,r,U⟩ := F.unscale hs hpos
  have he := (U.initial F hs hpos).trans hi
  obtain ⟨X,ν,h₀,hX,hh⟩ := Motion.reparametrize U.domain.window F.evolution.dim (U.expands F)
    (fun _ ht => U.smooth F hφ ht) hZ he
  have hx (M : ℝ) : ∃ t ∈ D, ∀ u, M < Motion.support X t u := by
    obtain ⟨t,ht,h⟩ := Time.unbounded U F M
    exact ⟨t,ht,by rw [hh ht]; exact h⟩
  refine ⟨D,X,ν,hX.maximal U.domain F.evolution.dim F.evolution.posφ F.evolution.contφ
    h₀ (U.infinite F) hx,a,r,U,fun _ ht => hh ht⟩

end UnifiedFlow
