module

public import UnifiedFlow.GRWDiff

/-! # The spatial maximum of the logarithmic test -/

@[expose] public section
noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open RadiiFlow RadiiFlow.Estimates RadiiFlow.Estimates.Least RadiiFlow.Gauss
open RadiiFlow.EvolutionTensor Spherical.Newton Homotopy Parabolic

namespace UnifiedFlow.GRW

variable {n : ℕ} (B : Body n) (u : Directions n) (i j a b : Fin n)


open GuanMa GuanMa.Parallel

private theorem log_jet {g : ℝ → ℝ} {a b : ℝ}
    (h : CircleJet g 0 a b) (hp : 0 < g 0) :
    ∃ d : ℝ → ℝ, d 0 = a ∧
      (∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt (fun s => Real.log (g s)) (d t) t) ∧
        HasDerivAt d (b - a^2) 0 := by
  refine ⟨fun s => deriv g s / g s,?_,?_,?_⟩
  · dsimp only
    rw [h.first.deriv,mul_div_cancel_left₀ _ hp.ne']
  · filter_upwards [h.diff,h.first.continuousAt.eventually_ne hp.ne'] with t ht he
    exact ht.hasDerivAt.log he
  · refine (h.second.div h.first hp.ne').congr_deriv ?_
    rw [h.first.deriv]
    field_simp

private theorem log_max {f g : ℝ → ℝ} {x y a b α : ℝ}
    (hf : CircleJet f 0 x y) (hg : CircleJet g 0 a b) (hp : 0 < f 0) (hq : 0 < g 0)
    (hm : ∀ t, Real.log (f t)/2 - α*Real.log (g t) ≤ Real.log (f 0)/2 - α*Real.log (g 0)) :
    x / 2 = α*a ∧ (y - x^2) / 2 ≤ α * (b-a^2) := by
  obtain ⟨d,hd,h₁,h₂⟩ := log_jet hf hp
  obtain ⟨e,he,h₃,h₄⟩ := log_jet hg hq
  let L (s) := α * Real.log (g s) - Real.log (f s) / 2
  let D (s) := α * e s - d s/2
  have hh (t) : L 0 ≤ L t := by unfold L; linarith only [hm t]
  have hw : ∀ᶠ s in 𝓝 (0:ℝ), HasDerivAt L (D s) s := by
    filter_upwards [h₁,h₃] with t ht hu
    exact (hu.const_mul α).sub (ht.div_const 2)
  have hz := (show IsLocalMin L 0 from Eventually.of_forall hh).hasDerivAt_eq_zero hw.self_of_nhds
  simp only [D,hd,he] at hz
  exact ⟨(sub_eq_zero.mp hz).symm,sub_nonneg.mp
    (WeakLimit.second_nonneg hh hw ((h₄.const_mul α).sub (h₂.div_const 2)))⟩

def slope := deriv (supportLine B u i) 0 / B.s u.val

def normLine (s : ℝ) := W (κ B (point B u i s))

theorem norm_jet (h : Hom B.s) (hs : B.Strict) :
    CircleJet (normLine B u i) 0 (2 * traceGrad B u i / W (κ B u))
      ((2 * lapEntry B u i + 2 * squares B u i) / W (κ B u)) := by
  let _ : Nonempty (Fin n) := ⟨i⟩
  let c := curve B u i
  have hc : ContDiffAt ℝ ∞ c 0 := by
    unfold c curve point circle
    fun_prop
  have he : c 0 = u.val := curve_zero B u i
  have hd : HasDerivAt c (direction B u i) 0 := point_deriv B u i
  have hf := fields_c B u h hs
  have heq : normLine B u i =ᶠ[𝓝 (0:ℝ)] (fun s => fields B u (c s)) := by
    have hh := regular_near u
    rw [← he] at hh
    filter_upwards [hc.continuousAt.eventually hh] with s h'
    let v := point B u i s
    have hv : (⟨_,Continuation.unit_mem h'.1⟩ : Directions n) = v := by
      apply Subtype.ext
      simp [v,Continuation.unit,c,curve]
    have hh' := EvolutionTensor.principal B u h'.1 h h'.2
    rw [hv] at hh'
    exact (normSq_eq hh' (hs v)).symm
  have hf' : ContDiffAt ℝ ∞ (fields B u) (c 0) := by rwa [he]
  have hm : ContDiffAt ℝ ∞ (normLine B u i) 0 :=
    (hf'.comp 0 hc).congr_of_eventuallyEq heq
  have hw := GRW.W_pos (fun j => k_pos B u j hs) i
  have hn : normLine B u i 0 = W (κ B u) := by simp [normLine]
  refine ⟨nearby hm,?_,?_⟩
  · have hh := (hf'.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hd
    refine (hh.congr_of_eventuallyEq heq).congr_deriv ?_
    rw [he,hn,mul_div_cancel₀ _ hw.ne']
    exact fields_first B u i h hs
  · have hr (s : ℝ) (hp : 0 < s) : fields B u (s • u.val) = fields B u u.val := by
      simp [fields,op,shape_ray B u h s hp]
    refine ((hm.derivWithin (m:=∞) (by simp)).differentiableAt (by simp)).hasDerivAt.congr_deriv ?_
    rw [hn,mul_div_cancel₀ _ hw.ne',heq.deriv.deriv_eq]
    exact (along_circle B u i hf hr).trans (fields_second B u i h hs)

def spatialResidual (α : ℝ) :=
  (lapEntry B u i + squares B u i) / W (κ B u) -
    2 * traceGrad B u i ^ 2 / (W (κ B u))^2 -
    α * (B.radii u i / B.s u.val - 1 - slope B u i ^ 2)

/-- The first equality is (3-10). The second assertion is the Hessian
inequality at the same point, evaluated along a principal great circle. -/
theorem spatial_contact {α : ℝ} (h : Hom B.s) (hs : B.Strict)
    (hm : ∀ v, Real.log (W (κ B v)) / 2 - α * Real.log (B.s v.val) ≤
      Real.log (W (κ B u)) / 2 - α * Real.log (B.s u.val)) :
    traceGrad B u i / W (κ B u) = α * slope B u i ∧ spatialResidual B u i α ≤ 0 := by
  have hp : 0 < normLine B u i 0 := by
    simp only [normLine,point_zero]
    exact GRW.W_pos (fun j => k_pos B u j hs) i
  have hq : 0 < supportLine B u i 0 := by rw [support_zero]; exact B.positive u
  obtain ⟨h₁,h₂⟩ := log_max (α:=α) (norm_jet B u i h hs) (support_jet B u i) hp hq
    (fun s => by simpa only [normLine,supportLine,point_zero] using hm (point B u i s))
  unfold spatialResidual slope
  constructor
  · rw [← h₁]
    ring
  · rw [sub_nonpos]
    apply le_trans _ h₂
    exact le_of_eq (by ring)

end UnifiedFlow.GRW
