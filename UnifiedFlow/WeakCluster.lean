module

public import UnifiedFlow.WeakEntropyMatch
public import UnifiedFlow.WeakMeasureSoliton
public import UnifiedFlow.WeakMeasureMoment
public import RadiiFlow.EntropyCritical
public import UnifiedFlow.BoundsVolume
import PaperLib.Geometry.Convex.MixedVolume.SmoothVolume
import PaperLib.Geometry.Convex.Blaschke
import ChristoffelMinkowski.SupportBody

/-! # The Hausdorff limits in §4.1

We use the auxiliary normalization in which the weighted moment is
constant. The time sequence supplied by the entropy estimate and the
sequence selected by Blaschke have the same Hausdorff limit.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory ConvexBody
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow

open RadiiFlow.Parabolic RadiiFlow.Entropy
namespace UnifiedFlow.WeakCluster

variable {n : ℕ} {p c a b : ℝ} {g : Profile n}
    {z : ℝ → Spherical.Space n} {hn : 0 < n}
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 180000

def Stationary (p : ℝ) (g : Profile n) (c : ℝ) (K : ConvexBody (Ambient n)) : Prop :=
  (0 : Ambient n) ∈ interior (K : Set (Ambient n)) ∧
  areaMeasure n K = (dω n).withDensity
    (fun u : Sphere n => ENNReal.ofReal (c * K.innerSupportFun u.val ^ (p-1) / g u))

theorem identify (F : RadiiFlow.Orbit.Evolution hn p g z)
    (ha : 0 < a) (hh : ∀ t, 0 ≤ t → ∀ u, supp z t u ∈ Icc a b) :
    ∃ c > (0:ℝ), ∀ (w : ℕ → ℝ) (B : ℕ → ConvexBody (Ambient n))
      (K : ConvexBody (Ambient n)), (∀ i, 0 ≤ w i) → Tendsto w atTop atTop →
      (∀ i, ∀ u : Sphere n, (B i).innerSupportFun u.val = supp z (w i) u) →
      Tendsto B atTop (𝓝 K) → Stationary p g c K := by
  obtain ⟨c,hc,h⟩ := WeakEntropy.near_sequence hn F ha hh
  refine ⟨c,hc,fun w B K hw₀ hw hB hK => ?_⟩
  obtain ⟨t,ht,_,hle,hd,hres⟩ := h w hw
  obtain ⟨J,L,l,hJ,ml,hL,hi,harea⟩ :=
    WeakMeasure.select F ha hh (t:=t) (fun i => (ht i).le) hc hres
  have he : K = L := WeakEntropy.same_limit hn F ha hh (w:=w ∘ l) (t:=t ∘ l)
    (fun i => hw₀ (l i)) (fun i => (ht (l i)).le) (ml.tendsto_atTop.eventually hle)
    (hd.comp ml.tendsto_atTop) (B:=B ∘ l) (J:=J ∘ l)
    (fun i => hB (l i)) (fun i => hJ (l i)) (hK.comp ml.tendsto_atTop) hL
  rw [he]
  exact ⟨hi,harea⟩

/-- Apply Blaschke selection after normalizing the volume as in (4-1).
The dilation factors stay in a compact subinterval of (0,∞). Passing
to a further subsequence recovers the limit at fixed moment. -/
theorem select (ha : 0 < a) (hh : ∀ t, 0 ≤ t → ∀ u, supp z t u ∈ Icc a b)
    {B : ℝ → ConvexBody (Ambient n)} (hB : ∀ t, 0 ≤ t → ∀ u : Sphere n,
      (B t).innerSupportFun u.val = supp z t u)
    {t : ℕ → ℝ} (ht : ∀ i, 0 ≤ t i) :
    ∃ (K : ConvexBody (Ambient n)) (l : ℕ → ℕ), StrictMono l ∧
      Tendsto (B ∘ (t ∘ l)) atTop (𝓝 K) := by
  obtain ⟨u⟩ := directions_nonempty n
  have hb := ha.trans_le ((hh 0 le_rfl u).1.trans (hh 0 le_rfl u).2)
  let H (i : ℕ) := Spherical.Space.S n (z (t i))
  let d (i : ℕ) := dilation (H i)
  let Q (i : ℕ) : ConvexBody (Ambient n) := d i • B (t i)
  have hc (i : ℕ) (v : Sphere n) : d i * supp z (t i) v ∈ Icc (a/b) (b/a) :=
    normalized_bounds (h:=H i) ha (hh _ (ht i)) v
  have hd (i : ℕ) : 0 < d i := by
    have hu : 0 < d i * supp z (t i) u := (div_pos ha hb).trans_le (hc i u).1
    exact pos_of_mul_pos_left hu (ha.le.trans (hh _ (ht i) u).1)
  have hi (i : ℕ) : d i ∈ Icc (a/b/b) (b/a/a) := by
    refine ⟨(div_le_iff₀ hb).mpr ?_, (le_div_iff₀ ha).mpr ?_⟩
    · exact (hc i u).1.trans (mul_le_mul_of_nonneg_left (hh _ (ht i) u).2 (hd i).le)
    · exact (mul_le_mul_of_nonneg_left (hh _ (ht i) u).1 (hd i).le).trans (hc i u).2
  have hq (i : ℕ) : (Q i : Set (Ambient n)) ⊆ Metric.closedBall 0 (b/a) := by
    intro x hx
    have h : x ∈ Approximation.body (normalized (H i)) := by
      intro v
      have hu := inner_le_innerSupportFun v.val hx
      rw [show Q i = d i • B (t i) from rfl,innerSupportFun_smul (hd i).le,hB _ (ht i)] at hu
      exact hu
    exact mem_closedBall_zero_iff.mpr (Approximation.body_norm_bound h (div_pos hb ha).le
      (fun v => (hc i v).2))
  have hcomp := ConvexBody.isCompact_setOf_subset (isCompact_closedBall (0 : Ambient n) (b/a))
  obtain ⟨J,_,l,ml,hl⟩ := hcomp.tendsto_subseq (x:=Q) (fun i => hq i)
  obtain ⟨δ,hδ,k,mk,hk⟩ := isCompact_Icc.tendsto_subseq (x:=d ∘ l) (fun i => hi (l i))
  have hδ' : 0 < δ := (div_pos (div_pos ha hb) hb).trans_le hδ.1
  refine ⟨δ⁻¹ • J,l ∘ k,ml.comp mk,?_⟩
  refine ((hk.inv₀ hδ'.ne').smul (hl.comp mk.tendsto_atTop)).congr'
    (Eventually.of_forall fun i => ?_)
  dsimp only [Function.comp_apply, Q]
  rw [smul_smul,inv_mul_cancel₀ (hd _).ne',one_smul]

/-- Uniqueness with the common moment removes the subsequence. -/
theorem convergence_of_unique (F : RadiiFlow.Orbit.Evolution hn p g z)
    (hu : ∀ {f j : Profile n} {d : ℝ},
      (∃ x : Spherical.Space n, ⇑(Spherical.Space.S n x) = f) →
      (∃ y : Spherical.Space n, ⇑(Spherical.Space.S n y) = j) →
      Soliton n p g f d → Soliton n p g j d →
      moment (dω n) g p f = moment (dω n) g p j → f = j)
    (ha : 0 < a) (hh : ∀ t, 0 ≤ t → ∀ u, supp z t u ∈ Icc a b)
    (hid : ∃ c > (0:ℝ), ∀ (w : ℕ → ℝ) (B : ℕ → ConvexBody (Ambient n))
      (K : ConvexBody (Ambient n)), (∀ i, 0 ≤ w i) → Tendsto w atTop atTop →
      (∀ i, ∀ u : Sphere n, (B i).innerSupportFun u.val = supp z (w i) u) →
      Tendsto B atTop (𝓝 K) → Stationary p g c K)
    (hreg : ∀ c > (0:ℝ), ∀ K, Stationary p g c K →
      K.IsSmoothStrictlyConvex ∧ (∀ u : Sphere n, K.gaussCurvature u =
        (c / g u)⁻¹ * K.innerSupportFun u.val ^ (1-p))) :
    ∃ (B : ℝ → ConvexBody (Ambient n)) (K : ConvexBody (Ambient n)) (c : ℝ),
      (∀ t, 0 ≤ t → ∀ u : Sphere n, (B t).innerSupportFun u.val = supp z t u) ∧
      Tendsto B atTop (𝓝 K) ∧ Stationary p g c K ∧ K.IsSmoothStrictlyConvex ∧
      Soliton n p g (fun u => K.innerSupportFun u.val) c ∧
      ((∀ t, 0 ≤ t → Symmetric (supp z t)) →
        Symmetric (fun u : Sphere n => K.innerSupportFun u.val)) := by
  choose B hB' using fun t : ℝ => WeakMeasure.exists_slice F (le_max_left 0 t)
  have hB (t : ℝ) (ht : 0 ≤ t) (u : Sphere n) :
      (B t).innerSupportFun u.val = supp z t u := by rw [hB',max_eq_right ht]
  obtain ⟨c,hc,h⟩ := hid
  have sub (w : ℕ → ℝ) (hw₀ : ∀ i, 0 ≤ w i) (hw : Tendsto w atTop atTop) :
      ∃ (K : ConvexBody (Ambient n)) (l : ℕ → ℕ), StrictMono l ∧
        Tendsto (fun i => B (w (l i))) atTop (𝓝 K) ∧
        Stationary p g c K ∧ K.IsSmoothStrictlyConvex ∧
        (∃ x : Spherical.Space n, ⇑(Spherical.Space.S n x) = fun u => K.innerSupportFun u.val) ∧
        Soliton n p g (fun u => K.innerSupportFun u.val) c ∧
        moment (dω n) g p (fun u => K.innerSupportFun u.val) = moment (dω n) g p (supp z 0) ∧
        ((∀ t, 0 ≤ t → Symmetric (supp z t)) →
          Symmetric (fun u : Sphere n => K.innerSupportFun u.val)) := by
    obtain ⟨K,l,ml,hK⟩ := select ha hh hB hw₀
    have hpos : ∀ i, 0 ≤ (w ∘ l) i := fun i => hw₀ (l i)
    have hsup (i : ℕ) (u : Sphere n) : ((B ∘ (w ∘ l)) i).innerSupportFun u.val =
        supp z ((w ∘ l) i) u := hB _ (hpos i) u
    have hstat := h _ _ K hpos (hw.comp ml.tendsto_atTop) hsup hK
    obtain ⟨hs,hg⟩ := hreg c hc K hstat
    obtain ⟨hx,he⟩ := WeakMeasure.soliton hn hstat.1 hs F.posφ hc hg
    exact ⟨K,l,ml,hK,hstat,hs,hx,he,WeakMeasure.moment_limit F hpos hsup hK hstat.1,
      WeakMeasure.symmetric hpos hsup hK⟩
  obtain ⟨K,_,_,_,hst,hs,hx,he,hm,hy⟩ :=
    sub (fun i => (i : ℝ)) Nat.cast_nonneg tendsto_natCast_atTop_atTop
  refine ⟨B,K,c,hB,?_,hst,hs,he,hy⟩
  apply tendsto_of_subseq_tendsto
  intro w hw
  have hw' : Tendsto (fun i => max 0 (w i)) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_max_right _ _) hw
  obtain ⟨L,l,ml,hL,_,_,hx',he',hm',_⟩ :=
    sub _ (fun i => le_max_left 0 (w i)) hw'
  have heq := hu hx hx' he he' (hm.trans hm'.symm)
  have heq' : K = L := eq_iff_forall_innerSupportFun_sphere_eq.mpr (congrFun heq)
  rw [heq']
  refine ⟨l,hL.congr' ?_⟩
  filter_upwards [(hw.comp ml.tendsto_atTop).eventually (eventually_ge_atTop 0)] with i hi
  exact congrArg B (max_eq_right hi)

/-- For p > 1, use uniqueness at the common weighted moment. -/
theorem convergence_of_identification (F : RadiiFlow.Orbit.Evolution hn p g z)
    (hp : 1 < p) (ha : 0 < a) (hh : ∀ t, 0 ≤ t → ∀ u, supp z t u ∈ Icc a b)
    (hid : ∃ c > (0:ℝ), ∀ (w : ℕ → ℝ) (B : ℕ → ConvexBody (Ambient n))
      (K : ConvexBody (Ambient n)), (∀ i, 0 ≤ w i) → Tendsto w atTop atTop →
      (∀ i, ∀ u : Sphere n, (B i).innerSupportFun u.val = supp z (w i) u) →
      Tendsto B atTop (𝓝 K) → Stationary p g c K)
    (hreg : ∀ c > (0:ℝ), ∀ K, Stationary p g c K →
      K.IsSmoothStrictlyConvex ∧ (∀ u : Sphere n, K.gaussCurvature u =
        (c / g u)⁻¹ * K.innerSupportFun u.val ^ (1-p))) :
    ∃ (B : ℝ → ConvexBody (Ambient n)) (K : ConvexBody (Ambient n)) (c : ℝ),
      (∀ t, 0 ≤ t → ∀ u : Sphere n, (B t).innerSupportFun u.val = supp z t u) ∧
      Tendsto B atTop (𝓝 K) ∧ Stationary p g c K ∧ K.IsSmoothStrictlyConvex ∧
      Soliton n p g (fun u => K.innerSupportFun u.val) c ∧
      ((∀ t, 0 ≤ t → Symmetric (supp z t)) →
        Symmetric (fun u : Sphere n => K.innerSupportFun u.val)) :=
  convergence_of_unique F
    (fun hx hy h₁ h₂ hm => Entropy.soliton_unique hn le_rfl hp F.contφ F.posφ hx hy h₁ h₂ hm)
    ha hh hid hreg

/-- The direct argument, using the entropy estimate and weak convergence. -/
theorem convergence (F : RadiiFlow.Orbit.Evolution hn p g z)
    (hp : 1 < p) (ha : 0 < a) (hh : ∀ t, 0 ≤ t → ∀ u, supp z t u ∈ Icc a b)
    (hreg : ∀ c > (0:ℝ), ∀ K, Stationary p g c K →
      K.IsSmoothStrictlyConvex ∧ (∀ u : Sphere n, K.gaussCurvature u =
        (c / g u)⁻¹ * K.innerSupportFun u.val ^ (1-p))) :
    ∃ (B : ℝ → ConvexBody (Ambient n)) (K : ConvexBody (Ambient n)) (c : ℝ),
      (∀ t, 0 ≤ t → ∀ u : Sphere n, (B t).innerSupportFun u.val = supp z t u) ∧
      Tendsto B atTop (𝓝 K) ∧ Stationary p g c K ∧ K.IsSmoothStrictlyConvex ∧
      Soliton n p g (fun u => K.innerSupportFun u.val) c ∧
      ((∀ t, 0 ≤ t → Symmetric (supp z t)) →
        Symmetric (fun u : Sphere n => K.innerSupportFun u.val)) :=
  convergence_of_identification F hp ha hh (identify F ha hh) hreg

end UnifiedFlow.WeakCluster
