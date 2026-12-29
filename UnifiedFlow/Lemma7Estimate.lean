module

public import UnifiedFlow.Lemma7Transfer
public import UnifiedFlow.Lemma7Claim

/-! # The estimates in Lemma 7, with uniformity in the time interval -/

@[expose] public section
noncomputable section

open Set Metric Real ConvexBody Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open RadiiFlow

namespace UnifiedFlow.Polar

variable {n : ℕ} {D : Set ℝ} {t p : ℝ} {φ : Profile n}

variable {a b : ℝ} {f : Ambient n → ℝ}

open Comparison

theorem interior_time (hD : Motion.Window D) (ht : t ∈ D) (ht₀ : 0 < t) :
    t ∈ interior D := by
  obtain ⟨s,_,h,h'⟩ := hD.later _ ht
  exact mem_interior_iff_mem_nhds.mpr (mem_of_superset (Icc_mem_nhds ht₀ h) h')

theorem exponent (hn : 0 < n) :
    -((n:ℝ)⁻¹+1)⁻¹ = -(n:ℝ) / (n+1) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  field_simp; ring

set_option maxHeartbeats 600000 in
/-- The polar estimate (3-6), with a second bound which also depends on
the initial density and holds up to time zero. -/
theorem theta_estimates (hn : 0 < n) (p : ℝ)
    (hs : Newton.Smooth f) (hp : ∀ u : Sphere n, 0 < f u.val)
    (ha : 0 < a) (hb : 0 < b) :
    let c := b⁻¹/2
    ∃ A > 0, ∃ B > 0, ∀ M : ℝ, ∃ Z > 0, ∀ {D : Set ℝ} (P : Family n D),
      Motion.Window D → ExpandsOn n p (fun v => f v.val) D P.h P.S →
      (∀ u, P.S 0 u ≤ M) → ∀ T ∈ D, (∀ t ∈ Icc 0 T, ∀ u, P.h t u ∈ Icc a b) →
      ∀ u, P.Θ p (fun v => f v.val) c T u ≤ Z ∧
        (0 < T → P.Θ p (fun v => f v.val) c T u ≤ A + B * T^(-(n:ℝ)/(n+1))) := by
  intro c
  have hc : 0 < c := half_pos (inv_pos.mpr hb)
  have hc' : c < b⁻¹ := half_lt_self (inv_pos.mpr hb)
  obtain ⟨L,hL,hbound⟩ := coefficient_bounds (U:=a⁻¹) p hs hp (inv_pos.mpr hb) hc'
  let r := (n:ℝ)⁻¹
  let C := L * (a⁻¹+c) + n
  let K := c * n * (L^r)⁻¹
  have hr : 0 < r := by unfold r; positivity
  have hC : 0 < C := by unfold C; positivity
  have hK : 0 < K := by unfold K; positivity
  refine ⟨cutoff C K r,cutoff_pos,weight K r,weight_pos hK hr,fun M => ?_⟩
  let m := L * (b^(n+2) * (a⁻¹)^(n+2) * M)
  refine ⟨max m (cutoff C K r), cutoff_pos.trans_le (le_max_right ..),?_⟩
  intro D P hD hf hM T hT hh u
  let G := P.Θ p (fun v => f v.val) c
  have ht := hD.nonneg _ hT
  have h₀ (s) (hz : s ∈ Icc 0 T) (v) : c < P.star s v :=
    hc'.trans_le ((P.B s).polar_bounds ha (hh s hz) v).1
  have he : Differential G C K r T := by
    intro s hz v hm
    have hz' : s ∈ Icc 0 T := ⟨hz.1.le,hz.2⟩
    obtain ⟨V,hV,hv⟩ := P.differential hn hs hp hf (interior_time hD (hD.slab hT hz') hz.1)
      ha hb (hh s hz') hc hc' hL hbound hm
    exact ⟨V,hV,fun _ => hv⟩
  have hcont := P.theta_continuous hD hf hT h₀
  have hpos (s) (hz : s ∈ Icc 0 T) (v) : 0 < G s v := P.theta_positive hp (h₀ s hz v)
  have hm (v) : G 0 v ≤ m := P.initial_theta ha (hh 0 (left_mem_Icc.mpr ht)) hM hL
    (fun z hz => (hbound z hz).2.1) v
  refine ⟨uniform hC hK hr hcont hpos he hm ht u,fun ht₀ => ?_⟩
  rw [← exponent hn]
  exact estimate hC hK hr hcont hpos he ht₀ u

set_option maxHeartbeats 600000 in
theorem density_estimates (hn : 0 < n) (p : ℝ)
    (hs : Newton.Smooth f) (hp : ∀ u : Sphere n, 0 < f u.val)
    (ha : 0 < a) (hb : 0 < b) :
    ∃ A > 0, ∃ B > 0, ∀ M : ℝ, ∃ Z > 0, ∀ {D : Set ℝ} (P : Family n D),
      Motion.Window D → ExpandsOn n p (fun v => f v.val) D P.h P.S →
      (∀ u, P.S 0 u ≤ M) → ∀ T ∈ D, (∀ t ∈ Icc 0 T, ∀ u, P.h t u ∈ Icc a b) →
      ∀ u, P.S T u ≤ Z ∧ (0 < T → P.S T u ≤ A + B * T^(-(n:ℝ)/(n+1))) := by
  let c := b⁻¹/2
  have hc : c < b⁻¹ := half_lt_self (inv_pos.mpr hb)
  obtain ⟨J,hJ,hbound⟩ := inverse_bounds (U:=a⁻¹) p hs hp (inv_pos.mpr hb) hc
  obtain ⟨A,hA,B,hB,h⟩ := theta_estimates hn p hs hp ha hb
  let d := (a^(n+2) * (b⁻¹)^(n+2))⁻¹
  have hd : 0 < d := by unfold d; positivity
  refine ⟨d*J*A,by positivity,d*J*B,by positivity,fun M => ?_⟩
  obtain ⟨Z,hZ,hz⟩ := h M
  refine ⟨d*J*Z,by positivity,?_⟩
  intro D P hD hf hM T hT hh u
  let v := (P.B T).dir u
  have h₀ := hh T (right_mem_Icc.mpr (hD.nonneg T hT))
  obtain ⟨hu,hu'⟩ := hz P hD hf hM T hT hh v
  have hg := (coeff_regular (p:=p) hs hp (inv_pos.mpr hb) hc (P.pair_mem ha h₀ v)).1
  have hle : P.S T u ≤ d*J*P.Θ p (fun v => f v.val) c T v := by
    rw [mul_assoc]
    exact ((P.B T).transfer ha hb h₀ u).trans
      (mul_le_mul_of_nonneg_left (P.inverse_bound ha h₀ hbound hg) hd.le)
  refine ⟨hle.trans (mul_le_mul_of_nonneg_left hu (mul_pos hd hJ).le),fun ht => ?_⟩
  exact (hle.trans (mul_le_mul_of_nonneg_left (hu' ht) (mul_pos hd hJ).le)).trans_eq (by ring)

end UnifiedFlow.Polar
