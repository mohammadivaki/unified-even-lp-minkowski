module

public import UnifiedFlow.Bounds
public import UnifiedFlow.FiniteDensity
public import UnifiedFlow.Data
public import UnifiedFlow.Expansion
public import UnifiedFlow.Started

/-! # The initial value problem before passage to the limit

The curvature and derivative estimates used for continuation are on
finite time intervals. The bounds retained for the limit argument
are the two support bounds in (4-1). -/

@[expose] public section
noncomputable section
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

open RadiiFlow
namespace UnifiedFlow
open RadiiFlow.Motion Parabolic
variable {n : ℕ} {p : ℝ} {φ s : Ambient n → ℝ} {Z : Surface n}
    {hn : 0 < n} {z : ℝ → Spherical.Space n}
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 200000

structure Start (hn : 0 < n) (p : ℝ) (φ s : Ambient n → ℝ) (Z : Surface n)
    (z : ℝ → Spherical.Space n) : Prop where
  support : restrictSphere s = Embedding.support Z
  smooth : Newton.Smooth s
  positive : ∀ u : Sphere n, 0 < s u.val
  initial : supp z 0 = scaledInitial p φ s
  started : Started hn p φ z
  bounds : ∃ l R : ℝ, 0 < l ∧ ∀ t, 0 ≤ t → ∀ u, supp z t u ∈ Icc l R

/-- Continue the normalized flow across each finite time by Lemmas 6–8. -/
theorem start (hn : 0 < n) (hp : -(n:ℝ)-1 < p)
    (hφ : Newton.Smooth φ) (hφ₀ : ∀ u : Sphere n, 0 < φ u.val)
    (hZ : InitialHypersurface Z) (h₀ : ∀ u, 0 < Embedding.support Z u)
    (had : Admissible p (restrictSphere φ) (Embedding.support Z)) :
    ∃ s z, Start hn p φ s Z z := by
  obtain ⟨s,hs,hpos,hstrict,he⟩ := Motion.initial_support hZ h₀
  have hs' : restrictSphere s = Embedding.support Z := he
  have data' : Admissible p (restrictSphere φ) (restrictSphere s) := by rwa [hs']
  have hb (t) (ht : 0 < t) (w : ℝ → Spherical.Space n) (hi : supp w 0 = scaledInitial p φ s)
      (hm : UnitMoment p φ (w 0)) (F : ∀ b ∈ Ioo 0 t, Slab n p φ b w) :
      Nonempty ((Orbit.Model n hn).Bounds (w '' Ico 0 t)) := by
    have hc : Convex ℝ (Ico (0:ℝ) t) := convex_Ico _ _
    have ht₀ : (0:ℝ) ∈ Ico 0 t := ⟨le_rfl,ht⟩
    have G := Trajectory.finite F
    have H := normalized_data hn hφ hφ₀ hs hpos hc ht₀ G hi data'
    obtain ⟨a,b,ha,hh⟩ := support_bounds hn hp hφ hφ₀ hc ht₀ G hm.1 hm.2 H
    obtain ⟨A,d,hA,hσ⟩ := finite_density hn hφ hφ₀ ht F ha hh
    obtain ⟨l,R,hl,hr,hR⟩ := radii_bounds hn hφ hφ₀ hc ht₀
      (fun s hst h => by rw [interior_Ico]; exact ⟨h,hst.2⟩) G ha hh hA hσ
    exact Regularity.bounds_ico hn le_rfl hφ hφ₀ ht F hl hr hR
  obtain ⟨z,hinit,hf,E⟩ := UnifiedFlow.normalized_global hn le_rfl hφ hφ₀ hs hpos hstrict hb
  have hc : Convex ℝ (Ici (0:ℝ)) := convex_Ici _
  have G := Trajectory.global hf
  have H := normalized_data hn hφ hφ₀ hs hpos hc le_rfl G hinit data'
  have hm := unit_initial (y := z 0) hφ hφ₀ hs hpos hinit
  obtain ⟨l,R,hl,hh⟩ := support_bounds hn hp hφ hφ₀ hc le_rfl G hm.1 hm.2 H
  exact ⟨s,z,hs',hs,hpos,hinit,⟨hf,E⟩,l,R,hl,hh⟩

/-- Undo the normalization and return to the original labels. For
p ≥ n+1 the outer sphere comparison gives infinite lifetime. -/
theorem start_motion (F : Start hn p φ s Z z) (hφ : Newton.Smooth φ)
    (hZ : InitialHypersurface Z) :
    ∃ D X ν, MaximalMotion n p (restrictSphere φ) Z D X ν ∧
      ∃ a r, Unscale n p φ s z D a r ∧
        ∀ t ∈ D, Motion.support X t = stretched a r (supp z) t := by
  let _ : Nonempty (Sphere n) := directions_nonempty _
  have E := F.started.evolution
  obtain ⟨D,a,r,U⟩ := F.started.unscale F.smooth F.positive
  have he : stretched a r (supp z) 0 = Embedding.support Z := by
    have hc : 0 < RadiiFlow.factor p (restrictSphere φ) (restrictSphere s) :=
      Entropy.scale_pos _ E.contφ E.posφ F.smooth.cont F.positive _
    funext u
    rw [stretched,U.zero,U.start,F.initial,← F.support]
    exact inv_mul_cancel_left₀ hc.ne' _
  have hf := Started.expands U F.started
  obtain ⟨X,ν,h₀,hX,hh⟩ := Motion.reparametrize U.domain.window le_rfl hf
    (fun _ ht => Started.smooth U F.started hφ ht) hZ he
  obtain ⟨l,R,hl,hb⟩ := F.bounds
  have hu := Started.unbounded U F.started hl (fun t ht u => (hb t ht u).1)
  have hc := Started.joint U F.started
  have hi := infinite_of_outer U.domain hf E.contφ E.posφ hc.1 hc.2 hu
  have hx (M : ℝ) : ∃ t ∈ D, ∀ u, M < Motion.support X t u := by
    obtain ⟨t,ht,h⟩ := hu M
    exact ⟨t,ht,by rw [hh ht]; exact h⟩
  exact ⟨D,X,ν,hX.maximal U.domain le_rfl E.posφ E.contφ h₀ hi hx,
    a,r,U,fun _ ht => hh ht⟩

end UnifiedFlow
