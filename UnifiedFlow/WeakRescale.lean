module

public import UnifiedFlow.WeakRescaleBody

@[expose] public section
noncomputable section
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
open RadiiFlow RadiiFlow.Motion RadiiFlow.Parabolic

namespace UnifiedFlow.WeakRescale

variable {n : ℕ} {p c : ℝ} {D : Set ℝ} {φ s : Ambient n → ℝ} {Z L : Surface n}
    {X : ℝ → Surface n} {ν : ℝ → Sphere n → Sphere n} {z : ℝ → Spherical.Space n}
    {a r : ℝ → ℝ} {hn : 0 < n} {g : Profile n}
    {B : ℝ → ConvexBody (Ambient n)} {K J : ConvexBody (Ambient n)}

set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 180000

/-- The physical time approaches the end of its lifetime exactly when the
auxiliary time tends to infinity. -/
theorem end_time (U : Unscale n p φ s z D a r) :
    Tendsto (fun t : D => r t.val) atTop atTop := by
  apply tendsto_atTop.2
  intro x
  have hh : max 0 x ∈ r '' D := by rw [U.range]; exact le_max_left _ _
  obtain ⟨t,ht,he⟩ := hh
  filter_upwards [eventually_ge_atTop (⟨t,ht⟩ : D)] with u hu
  exact (le_max_right _ x).trans (he ▸ U.mono.monotoneOn ht u.prop hu : max 0 x ≤ r u.val)

/-- The auxiliary dilation cancels in the volume normalization. -/
theorem support_at (F : Started hn p φ z) (U : Unscale n p φ s z D a r)
    (G : MaximalMotion n p (restrictSphere φ) Z D X ν)
    (h : ∀ t ∈ D, Motion.support X t = stretched a r (supp z) t)
    (hB : ∀ t, 0 ≤ t → ∀ u : Sphere n, (B t).innerSupportFun u.val = supp z t u)
    (t : D) : Embedding.support (rescale (X t.val)) = normalized (sh (B (r t.val))) := by
  have hv := Hausdorff.volume_pos (G.flow.surface _ t.prop)
  have he : ⇑(Embedding.support (X t.val)) = stretched a r (supp z) t.val := h _ t.prop
  have hb : sh (B (r t.val)) = Spherical.Space.S n (z (r t.val)) :=
    ContinuousMap.ext (hB _ (U.maps t.prop))
  rw [support_rescale hv,hb]
  ext u
  change dilation (Embedding.support (X t.val)) * (⇑(Embedding.support (X t.val))) u =
    dilation (supp z (r t.val)) * supp z (r t.val) u
  rw [he,← F.dilation_eq U t.prop,mul_assoc]
  rfl

/-- Transfer a Hausdorff limit to the rescaled physical motion, then
apply the geometric C¹ estimate to the normalized supports. No derivative
estimate along the evolving flow enters the proof. -/
theorem transfer (F : Started hn p φ z) (U : Unscale n p φ s z D a r)
    (G : MaximalMotion n p (restrictSphere φ) Z D X ν)
    (h : ∀ t ∈ D, Motion.support X t = stretched a r (supp z) t)
    (hB : ∀ t, 0 ≤ t → ∀ u : Sphere n, (B t).innerSupportFun u.val = supp z t u)
    (hK : Tendsto B atTop (𝓝 K)) (h₀ : (0 : Ambient n) ∈ interior (K : Set (Ambient n)))
    (hsm : K.IsSmoothStrictlyConvex)
    (hsol : Soliton n p (restrictSphere φ) (fun u => K.innerSupportFun u.val) c) :
    ∃ (L : Surface n) (J : ConvexBody (Ambient n)) (Q : D → ConvexBody (Ambient n)) (d : ℝ),
      InitialHypersurface L ∧ Embedding.Outward L id ∧
      V (Embedding.support L) = ball n ∧ Soliton n p (restrictSphere φ) (Embedding.support L) d ∧
      (∀ u : Sphere n, Embedding.support L u =
        dilation (fun v => K.innerSupportFun v.val) * K.innerSupportFun u.val) ∧
      (∀ t : D, Hausdorff.Rescaled (X t.val) (Q t)) ∧
      Hausdorff.StationaryBody p (restrictSphere φ) L J d ∧ Tendsto Q atTop (𝓝 J) ∧
      Hausdorff.C1 atTop (fun t : D => extend (Embedding.support (rescale (X t.val))))
        (extend (Embedding.support L)) := by
  obtain ⟨L,J,d,hL,hν,hv,he,hs,hJ⟩ := realize hn h₀ hsm hsol
  choose Q hQ using fun t : D =>
    Hausdorff.rescaled (G.flow.surface _ t.prop) (G.flow.positive _ t.prop)
  have hq (t) : sh (Q t) = normalized (sh (B (r t.val))) :=
    (enclosed_sh (hQ t).enclosed).trans (support_at F U G h hB t)
  have hj : sh J = normalized (sh K) := (enclosed_sh hJ.enclosed).trans hs
  have ht : Tendsto Q atTop (𝓝 J) := by
    have H := tendsto_iff_dist_tendsto_zero.mp ((normalized_tendsto hK h₀).comp (end_time U))
    rw [tendsto_iff_dist_tendsto_zero]
    simpa only [Function.comp_apply,← hq,← hj,metric] using H
  refine ⟨L,J,Q,d,hL,hν,hv,he,fun u => ?_,hQ,hJ,ht,?_⟩
  · rw [hs]; rfl
  · have H := Hausdorff.c1_of_hausdorff (fun t => (hQ t).enclosed.smooth) hJ.enclosed.smooth ht
    simpa only [(fun t => (hQ t).enclosed.support),hJ.enclosed.support] using H

end UnifiedFlow.WeakRescale
