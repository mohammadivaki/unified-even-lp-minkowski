module

public import UnifiedFlow.WeakMeasureIdentify
public import RadiiFlow.Parabolic
public import RadiiFlow.EntropyMixed
import ChristoffelMinkowski.SupportBody
import PaperLib.Geometry.Convex.Blaschke

/-! # Section 4.1. Blaschke selection and the weak equation

On each smooth slice the surface area measure has density equal to
the product of the principal radii. The entropy argument supplies
the times and the residuals against sphere tests. We select a
Hausdorff convergent subsequence and identify the area measure
of its limit before invoking regularity.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory ConvexBody
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow

namespace UnifiedFlow.WeakMeasure

variable {n : ℕ} {p c a b : ℝ} {φ : Profile n}
    {B : ℕ → ConvexBody (Ambient n)} {K : ConvexBody (Ambient n)}

    {hn : 0 < n} {z : ℝ → Spherical.Space n}

open RadiiFlow.Parabolic ChristoffelMinkowski.Introduction

theorem slice {t : ℝ} (F : RadiiFlow.Orbit.Evolution hn p φ z) (ht : 0 ≤ t) :
    ∃ K : ConvexBody (Ambient n), (∀ u : Sphere n, K.innerSupportFun u.val = supp z t u) ∧
       (∀ f : C(Sphere n,ℝ), (∫ u, f u ∂areaMeasure n K) = ∫ u, f u * dens n z t u ∂dω n) := by
  have hm := F.motion t ht
  have hp : ∀ u, 0 < supp z t u := fun u => (hm.2 u).1
  have hd : HasDensity n (supp z t) (dens n z t) := hm.1
  obtain ⟨A,hA,hH,hS⟩ := RadiiFlow.Entropy.support_of_profile ⟨z t,rfl⟩ hp hd
  refine ⟨supportBody A,fun u => (supportBody_sphere A hA u).trans (congrFun hH u),fun f => ?_⟩
  rw [← hS]
  exact integral_areaMeasure A hA (le_refl n) f

theorem exists_slice {t : ℝ} (F : RadiiFlow.Orbit.Evolution hn p φ z) (ht : 0 ≤ t) :
    ∃ K : ConvexBody (Ambient n), ∀ u : Sphere n, K.innerSupportFun u.val = supp z t u := by
  obtain ⟨A,hA,_⟩ := slice F ht
  exact ⟨A,hA⟩

theorem slice_integral {t : ℝ} (F : RadiiFlow.Orbit.Evolution hn p φ z)
    (ht : 0 ≤ t) (hK : ∀ u : Sphere n, K.innerSupportFun u.val = supp z t u)
    (f : C(Sphere n,ℝ)) :
    (∫ u, f u ∂areaMeasure n K) = ∫ u, f u * dens n z t u ∂dω n := by
  obtain ⟨A,hA,h⟩ := slice F ht
  have he : K = A := eq_iff_forall_innerSupportFun_sphere_eq.mpr
    (fun u => (hK u).trans (hA u).symm)
  rw [he]
  exact h f

theorem orbit_limit (F : RadiiFlow.Orbit.Evolution hn p φ z)
    {t : ℕ → ℝ} (ht : ∀ i, 0 ≤ t i)
    (he : ∀ i, ∀ u : Sphere n, (B i).innerSupportFun u.val = supp z (t i) u)
    (hB : Tendsto B atTop (𝓝 K)) (hK : (0 : Ambient n) ∈ interior (K : Set (Ambient n))) (hc : 0 < c)
    (hres : ∀ f : C(Sphere n,ℝ), Tendsto (fun i =>
       (∫ u, f u * dens n z (t i) u ∂dω n) -
       ∫ u, f u * (c * supp z (t i) u ^ (p-1) / φ u) ∂dω n) atTop (𝓝 0)) :
    areaMeasure n K = (dω n).withDensity
      (fun u : Sphere n => ENNReal.ofReal (c * K.innerSupportFun u.val ^ (p-1) / φ u)) := by
  apply identify hB hK F.contφ F.posφ hc
  intro f
  refine (hres f).congr' (Eventually.of_forall fun i => ?_)
  dsimp only
  rw [slice_integral F (ht i) (he i) f]
  simp_rw [he i]

theorem select (F : RadiiFlow.Orbit.Evolution hn p φ z)
    (ha : 0 < a) (hh : ∀ t, 0 ≤ t → ∀ u, supp z t u ∈ Icc a b)
    {t : ℕ → ℝ} (ht : ∀ i, 0 ≤ t i) (hc : 0 < c)
    (hres : ∀ f : C(Sphere n,ℝ), Tendsto (fun i =>
       (∫ u, f u * dens n z (t i) u ∂dω n) -
       ∫ u, f u * (c * supp z (t i) u ^ (p-1) / φ u) ∂dω n) atTop (𝓝 0)) :
    ∃ (B : ℕ → ConvexBody (Ambient n)) (K : ConvexBody (Ambient n)) (l : ℕ → ℕ),
      (∀ i, ∀ u : Sphere n, (B i).innerSupportFun u.val = supp z (t i) u) ∧
      StrictMono l ∧ Tendsto (B ∘ l) atTop (𝓝 K) ∧
      (0 : Ambient n) ∈ interior (K : Set (Ambient n)) ∧
      areaMeasure n K = (dω n).withDensity
      (fun u : Sphere n => ENNReal.ofReal (c * K.innerSupportFun u.val ^ (p-1) / φ u)) := by
  choose B hB using fun i => exists_slice F (ht i)
  obtain ⟨u⟩ := directions_nonempty n
  have hR := ha.trans_le ((hh 0 le_rfl u).1.trans (hh 0 le_rfl u).2)
  have hb (i : ℕ) : (B i : Set (Ambient n)) ⊆ Metric.closedBall 0 b := by
    intro x hx
    have hi : x ∈ Approximation.body (supp z (t i)) := by
      intro v
      exact (inner_le_innerSupportFun v.val hx).trans_eq (hB i v)
    exact mem_closedBall_zero_iff.mpr (Approximation.body_norm_bound hi hR.le
      (fun v => (hh _ (ht i) v).2))
  have hcomp := ConvexBody.isCompact_setOf_subset (isCompact_closedBall (0 : Ambient n) b)
  obtain ⟨K,_,l,ml,hl⟩ := hcomp.tendsto_subseq (x:=B) (fun i => hb i)
  have hK := limit_inside hl ha (fun i v => (hh _ (ht (l i)) v).1.trans_eq (hB _ _).symm)
  exact ⟨B,K,l,hB,ml,hl,hK,orbit_limit (B:=B ∘ l) (t:=t ∘ l) F
    (fun i => ht (l i)) (fun i => hB (l i)) hl hK hc (fun f => (hres f).comp ml.tendsto_atTop)⟩

end UnifiedFlow.WeakMeasure
