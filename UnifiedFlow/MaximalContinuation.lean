module

public import UnifiedFlow.MaximalComparison

@[expose] public section
noncomputable section
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

open RadiiFlow
namespace UnifiedFlow
open Motion Parabolic
variable {n : ℕ} {p a b t T c m M : ℝ} {D E : Set ℝ} {φ s : Ambient n → ℝ}
    {X Y : ℝ → Surface n} {ν μ : ℝ → Sphere n → Sphere n}
    {z : ℝ → Spherical.Space n} {H S : ℝ → Profile n}
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 180000

namespace Nonextendible
variable (F : Nonextendible p (restrictSphere φ) D X ν)
include F

/-- If the original hypersurfaces lie between two fixed spheres, the
normalized ones do as well. The volume in the auxiliary normalization is
nondecreasing, so the dilation taking a normalized slice back to the
original solution is bounded above. -/
theorem normalized_bounds (hn : 0 < n) (hφ : Newton.Smooth φ)
    (hp : ∀ u : Sphere n, 0 < φ u.val) (hm : 0 < m) (hM : 0 < M)
    (hB : ∀ τ ∈ D, ∀ u, Motion.support X τ u ∈ Icc m M)
    (hc : 0 < c) (hi : ∀ u, c * supp z 0 u = Motion.support X 0 u)
    (G : Slab n p φ T z) (hu : UnitMoment p φ (z 0)) (ht : t ∈ Ico 0 T) :
    ∀ u, supp z t u ∈ Icc (m/(M/(m/c))) (M/c) := by
  let _ : Nonempty (Sphere n) := directions_nonempty _
  have hT := ht.1.trans_lt ht.2
  obtain ⟨d,hcd,τ,hτ,he⟩ := F.represents_slab hn hφ hp G hc hi ht
  have hd := hc.trans_le hcd
  have h₀ : (0:ℝ) ∈ Icc 0 T := left_mem_Icc.mpr hT.le
  have ht' := Ico_subset_Icc_self ht
  have hj (u) : supp z 0 u ∈ Icc (m/c) (M/c) := by
    have hu := hB 0 F.domain.initial u
    rw [← hi,mul_comm] at hu
    exact ⟨(div_le_iff₀ hc).mpr hu.1,(le_div_iff₀ hc).mpr hu.2⟩
  have hj' (u) : supp z t u ∈ Icc (m/d) (M/d) := by
    have hu := hB τ hτ u
    rw [← he,mul_comm] at hu
    exact ⟨(div_le_iff₀ hd).mpr hu.1,(le_div_iff₀ hd).mpr hu.2⟩
  have path : Entropy.SmoothPath (Icc 0 T) (supp z) := by
    refine ⟨z,G.cont,?_,fun _ _ => rfl⟩
    rw [interior_Icc]
    exact fun s hs => (G.diff hφ s hs).differentiableWithinAt
  have hη := Entropy.initial_eta_le hn le_rfl hφ.cont hp (convex_Icc 0 T) h₀
    path G.eqn hu.1 ht' ht.1
  have h₁ := Entropy.eta_comparison le_rfl hφ.cont hp ⟨z 0,rfl⟩
    (G.eqn 0 h₀).1 (div_pos hm hc) hj
  have h₂ := Entropy.eta_comparison le_rfl hφ.cont hp ⟨z t,rfl⟩
    (G.eqn t ht').1 (div_pos hm hd) hj'
  have hv := div_pos (Entropy.omega_pos (dω n)) (Entropy.mass_pos (dω n) hφ.cont hp)
  have he' : (m/c)^(n+1) ≤ (M/d)^(n+1) :=
    (mul_le_mul_iff_left₀ hv).mp (h₁.1.trans (hη.trans h₂.2))
  have hk : m/c ≤ M/d := by
    by_contra! h
    exact (pow_lt_pow_left₀ h (div_pos hM hd).le (by omega : n+1 ≠ 0)).not_ge he'
  have hk' : d ≤ M/(m/c) := (le_div_iff₀ (div_pos hm hc)).mpr
    (by rw [mul_comm]; exact (le_div_iff₀ hd).mp hk)
  exact fun u => ⟨(div_le_div_of_nonneg_left hm.le hd hk').trans (hj' u).1,
    (hj' u).2.trans (div_le_div_of_nonneg_left hM.le hc hcd)⟩

/-- Under a putative uniform upper bound for the original support,
Lemmas 6–8 give continuation through every finite auxiliary time. -/
theorem continuation (hn : 0 < n) (hφ : Newton.Smooth φ)
    (hp : ∀ u : Sphere n, 0 < φ u.val) (hm : 0 < m) (hM : 0 < M)
    (hB : ∀ τ ∈ D, ∀ u, Motion.support X τ u ∈ Icc m M)
    (hs : Newton.Smooth s) (hpos : ∀ u : Sphere n, 0 < s u.val)
    (hstrict : ∀ u v : Sphere n, ⟪u.val,v.val⟫ = 0 →
      0 < Newton.form s u.val v.val v.val)
    (he : restrictSphere s = Embedding.support (X 0)) :
    ∃ (z : ℝ → Spherical.Space n) (l : ℝ), 0 < l ∧ Started hn p φ z ∧
      supp z 0 = scaledInitial p φ s ∧ ∀ t, 0 ≤ t → ∀ u, l ≤ supp z t u := by
  let _ : Nonempty (Sphere n) := directions_nonempty _
  let f := RadiiFlow.factor p (restrictSphere φ) (restrictSphere s)
  have hf : 0 < f := Entropy.scale_pos _ hφ.cont hp hs.cont hpos _
  let c := f⁻¹
  have hc : 0 < c := inv_pos.mpr hf
  let l := m/(M/(m/c))
  have hl : 0 < l := by unfold l; positivity
  have hi {w : ℝ → Spherical.Space n} (hw : supp w 0 = scaledInitial p φ s)
      (u : Sphere n) : c * supp w 0 u = Motion.support X 0 u := by
    rw [hw,Motion.support,← he]
    exact inv_mul_cancel_left₀ hf.ne' _
  have hb (t) (ht : 0 < t) (w : ℝ → Spherical.Space n) (hw : supp w 0 = scaledInitial p φ s)
      (hu : UnitMoment p φ (w 0)) (G : ∀ b ∈ Ioo 0 t, Slab n p φ b w) :
      Nonempty ((Orbit.Model n hn).Bounds (w '' Ico 0 t)) := by
    have hh (r) (hr : r ∈ Ico 0 t) (u) : supp w r u ∈ Icc l (M/c) := by
      obtain ⟨q,hq,hq'⟩ := exists_between hr.2
      exact F.normalized_bounds hn hφ hp hm hM hB hc (hi hw) (G _ ⟨hr.1.trans_lt hq,hq'⟩)
        hu ⟨hr.1,hq⟩ u
    obtain ⟨A,d,hA,hσ⟩ := finite_density hn hφ hp ht G hl hh
    obtain ⟨a,b,ha,h₁,h₂⟩ := radii_bounds hn hφ hp (convex_Ico 0 t) (show (0:ℝ) ∈ Ico 0 t from ⟨le_rfl,ht⟩)
      (fun r hr h => by rw [interior_Ico]; exact ⟨h,hr.2⟩)
      (Trajectory.finite G) hl hh hA hσ
    exact Regularity.bounds_ico hn le_rfl hφ hp ht G ha h₁ h₂
  obtain ⟨w,hw,G,E⟩ := UnifiedFlow.normalized_global hn le_rfl hφ hp hs hpos hstrict hb
  have hu := unit_initial (y := w 0) hφ hp hs hpos hw
  refine ⟨w,l,hl,⟨G,E⟩,hw,fun t ht u => ?_⟩
  have ht' : t ∈ Ico 0 (t+1) := ⟨ht,lt_add_one _⟩
  exact (F.normalized_bounds hn hφ hp hm hM hB hc (hi hw)
    (G _ (ht.trans_lt ht'.2)) hu ht' u).1

/-- No ball contains all the slices of a nonextendible solution. -/
theorem unbounded (hn : 0 < n) (hφ : Newton.Smooth φ)
    (hp : ∀ u : Sphere n, 0 < φ u.val) (M : ℝ) :
    ∃ t ∈ D, ∃ u, M < Motion.support X t u := by
  let _ : Nonempty (Sphere n) := directions_nonempty _
  by_contra! hu
  have h₀ := F.domain.initial
  have hz := F.flow.surface _ h₀
  have hh := F.flow.positive _ h₀
  obtain ⟨s,hs,hpos,hstrict,he⟩ := Motion.initial_support hz hh
  obtain ⟨S,hf,ch,_⟩ := F.flow.support_flow F.domain.window le_rfl
  have cont := Entropy.slice_cont ch h₀
  obtain ⟨m,hm,hl⟩ := isCompact_univ.exists_forall_le' cont.continuousOn (fun u _ => hh u)
  have hB (τ) (hτ : τ ∈ D) (u) : Motion.support X τ u ∈ Icc m M :=
    ⟨(hl u (mem_univ _)).trans (increasing F.domain hf hp u h₀ hτ (F.domain.slab hτ).1),hu τ hτ u⟩
  obtain ⟨v⟩ := directions_nonempty n
  have hM := (hh v).trans_le (hu 0 h₀ v)
  obtain ⟨w,l,hl,G,hw,hh'⟩ := F.continuation hn hφ hp hm hM hB hs hpos hstrict he
  obtain ⟨J,A,r,U⟩ := G.unscale hs hpos
  have he' : stretched A r (supp w) 0 = Embedding.support (X 0) := by
    have hc : 0 < RadiiFlow.factor p (restrictSphere φ) (restrictSphere s) :=
      Entropy.scale_pos _ hφ.cont hp hs.cont hpos _
    funext u
    rw [stretched,U.zero,U.start,hw,← he]
    exact inv_mul_cancel_left₀ hc.ne' _
  obtain ⟨Y,μ,hY,H,hH⟩ := Motion.reparametrize U.domain.window le_rfl (Started.expands U G)
    (fun _ ht => Started.smooth U G hφ ht) hz he'
  obtain ⟨hsub,heq⟩ := F.agrees hφ hp U.domain H hY
  obtain ⟨t,ht,ht'⟩ := Started.unbounded U G hl hh' M
  have h := hu t (hsub ht) v
  rw [Motion.support,heq ht] at h
  exact (ht' v).not_ge ((congrFun (hH ht) v).symm.trans_le h)

end Nonextendible
end UnifiedFlow
