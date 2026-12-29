module

public import UnifiedFlow.WeakMeasure
public import UnifiedFlow.Symmetry

/-! # The conserved moment and symmetry of a Hausdorff limit -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory ConvexBody
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow

namespace UnifiedFlow.WeakMeasure

variable {n : ℕ} {p c a b : ℝ} {φ : Profile n}
    {B : ℕ → ConvexBody (Ambient n)} {K : ConvexBody (Ambient n)}

    {hn : 0 < n} {z : ℝ → Spherical.Space n} {w : ℕ → ℝ}

open RadiiFlow.Parabolic RadiiFlow.Entropy

theorem moment_continuity (hK : Tendsto B atTop (𝓝 K))
    (h0 : (0 : Ambient n) ∈ interior (K : Set (Ambient n)))
    (hφ : Continuous φ) (hp : ∀ u, 0 < φ u) :
    Tendsto (fun i => moment (dω n) φ p (fun u => (B i).innerSupportFun u.val)) atTop
      (𝓝 (moment (dω n) φ p (fun u => K.innerSupportFun u.val))) := by
  simpa only [rhs,one_apply,one_mul,add_sub_cancel_right,moment]
    using rhs_integral (p:=p+1) (c:=1) hK h0 hφ hp 1

theorem moment_limit (F : RadiiFlow.Orbit.Evolution hn p φ z) (hw₀ : ∀ i, 0 ≤ w i)
    (hB : ∀ i, ∀ u : Sphere n, (B i).innerSupportFun u.val = supp z (w i) u)
    (hK : Tendsto B atTop (𝓝 K)) (h0 : (0 : Ambient n) ∈ interior (K : Set (Ambient n))) :
    moment (dω n) φ p (fun u => K.innerSupportFun u.val) = moment (dω n) φ p (supp z 0) := by
  refine tendsto_nhds_unique (moment_continuity hK h0 F.contφ F.posφ) ?_
  refine tendsto_const_nhds.congr' (Eventually.of_forall fun i => ?_)
  dsimp only
  rw [funext (hB i)]
  exact F.init.trans (F.conserved (hw₀ i)).symm

theorem support_pointwise (hK : Tendsto B atTop (𝓝 K)) (u : Sphere n) :
    Tendsto (fun i => (B i).innerSupportFun u.val) atTop (𝓝 (K.innerSupportFun u.val)) :=
  support_continuous.continuousAt.tendsto.comp (hK.prodMk_nhds tendsto_const_nhds)

theorem symmetric (hw₀ : ∀ i, 0 ≤ w i)
    (hB : ∀ i, ∀ u : Sphere n, (B i).innerSupportFun u.val = supp z (w i) u)
    (hK : Tendsto B atTop (𝓝 K)) (he : ∀ t, 0 ≤ t → Symmetric (supp z t)) :
    Symmetric (fun u : Sphere n => K.innerSupportFun u.val) := by
  intro u
  refine tendsto_nhds_unique (support_pointwise hK (-u)) ?_
  refine (support_pointwise hK u).congr' (Eventually.of_forall fun i => ?_)
  exact (hB i u).trans ((he _ (hw₀ i) u).symm.trans (hB i (-u)).symm)

end UnifiedFlow.WeakMeasure
