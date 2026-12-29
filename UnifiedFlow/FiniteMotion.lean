module

public import UnifiedFlow.FiniteClock

@[expose] public section
noncomputable section
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

open RadiiFlow
namespace UnifiedFlow
open RadiiFlow.Parabolic
variable {n : ℕ} {p a b t T : ℝ} {D : Set ℝ} {φ : Ambient n → ℝ}
    {z : ℝ → Spherical.Space n}
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 180000

namespace FiniteClock

structure Expander (n : ℕ) (p T : ℝ) (φ : Ambient n → ℝ)
    (z : ℝ → Spherical.Space n) (R : ℝ) (D : Set ℝ) (A r : ℝ → ℝ) : Prop
    extends Change n p T A r D where
  cont : Continuous A
  start : A 0 = 1
  bound : ∀ s ∈ Ico 0 T, A s ∈ Icc 1 R
  growth : ∀ s ∈ Ico 0 T, HasDerivAt A (A s *
    eta (restrictSphere φ) (supp z s) (dens n z s)) s

theorem expander (hn : 0 < n) (hφ : Newton.Smooth φ) (hφ₀ : ∀ u : Sphere n, 0 < φ u.val)
    (hT : 0 < T) (F : ∀ s ∈ Ioo 0 T, Slab n p φ s z) (ha : 0 < a) (hb : 0 < b)
    (hh : ∀ s ∈ Ico 0 T, ∀ u, supp z s u ∈ Icc a b) :
    ∃ (R : ℝ) (D : Set ℝ) (A r : ℝ → ℝ), Expander n p T φ z R D A r := by
  let f := Trajectory.finite F
  have hz : Entropy.SmoothPath (Ico 0 T) (supp z) :=
    ⟨z,f.cont,f.diff hφ,fun _ _ => rfl⟩
  let g := fun t => eta (restrictSphere φ) (supp z t) (dens n z t)
  have hc : ContinuousOn g (Ico 0 T) :=
    (Entropy.flow_of_normalized hn le_rfl hφ.cont hφ₀ hz f.eqn).contc
  obtain ⟨m,M,hm,hM,h⟩ := Estimates.eta_from_bounds le_rfl hφ.cont hφ₀ f.eqn ha hb
    (fun s hs _ => hh s hs)
  obtain ⟨A,ca,hp,h₀,he⟩ := dilation hT hM hc
    (fun s hs => ⟨hm.le.trans (h s hs hs.1).1,(h s hs hs.1).2⟩)
  have hb' (s) (hs : s ∈ Ico 0 T) := (he s hs).2.1
  obtain ⟨D,r,hr⟩ := change n p hT ca hp hb'
  exact ⟨_,D,A,r,hr,ca,h₀,hb',fun s hs => (he s hs).2.2⟩

variable {A r : ℝ → ℝ} {R : ℝ}

def state (A r : ℝ → ℝ) (z : ℝ → Spherical.Space n) (t : ℝ) :=
  A (r t) • z (r t)

theorem support : supp (state A r z) = stretched A r (supp z) := by
  funext t u
  rw [supp,state,map_smul]
  rfl

theorem density : dens n (state A r z) =
    stretched (fun t => A t ^ n) r (dens n z) := by
  funext t u
  rw [dens,state,Spherical.Space.homogeneous]
  change A (r t) ^ n * Spherical.Space.P n n (z (r t)) u / _ = _
  rw [mul_div_assoc]
  rfl

namespace Expander
variable (U : Expander n p T φ z R D A r)
include U

theorem maps : MapsTo r D (Ico 0 T) := fun _ h => U.range ▸ mem_image_of_mem r h

theorem mapsClosed (ht : t ∈ D) : MapsTo r (Icc 0 t) (Icc 0 (r t)) :=
  fun _ hs => ⟨(U.maps (U.window.slab ht hs)).1,U.mono.monotoneOn (U.window.slab ht hs) ht hs.2⟩

theorem pos (ht : t ∈ D) : 0 < A (r t) := zero_lt_one.trans_le (U.bound _ (U.maps ht)).1

theorem increasing (ht : t ∈ D) (ht₀ : 0 < t) : 0 < r t :=
  U.zero ▸ U.mono U.window.start ht ht₀

theorem rcont : ContinuousOn r D :=
  fun t ht => (U.clock t ht).continuousAt.continuousWithinAt

theorem state_cont (F : ∀ s ∈ Ioo 0 T, Slab n p φ s z) :
    ContinuousOn (state A r z) D :=
  (U.cont.comp_continuousOn U.rcont).smul ((Trajectory.finite F).cont.comp U.rcont U.maps)

theorem state_diff (hφ : Newton.Smooth φ) (F : ∀ s ∈ Ioo 0 T, Slab n p φ s z)
    (ht : t ∈ D) (ht₀ : 0 < t) : DifferentiableOn ℝ (state A r z) (Ioo 0 t) := by
  have hs : r t ∈ Ioo 0 T := ⟨U.increasing ht ht₀,(U.maps ht).2⟩
  intro u hu
  have hu' := U.window.slab ht (Ioo_subset_Icc_self hu)
  have hd := (U.clock _ hu').differentiableAt
  have ha := (U.growth _ (U.maps hu')).differentiableAt
  have hr : r u ∈ Ioo 0 (r t) := ⟨U.increasing hu' hu.1,U.mono hu' ht hu.2⟩
  have hz := (F _ hs).diff hφ _ hr
  exact ((ha.comp u hd).smul (F := Spherical.Space n) (f := z ∘ r)
    (hz.comp u hd)).differentiableWithinAt

theorem expands (F : ∀ s ∈ Ioo 0 T, Slab n p φ s z) :
    ExpandsOn n p (restrictSphere φ) D (supp (state A r z)) (dens n (state A r z)) := by
  rw [support,density]
  intro t ht
  have ha := U.pos ht
  have hr := U.maps ht
  have hf := (Trajectory.finite F).eqn _ hr
  refine ⟨hf.1.scale ha,fun u => ⟨mul_pos ha (hf.2 u).1,?_⟩⟩
  have hd := (((U.growth _ hr).hasDerivWithinAt).mul (hf.2 u).2).comp t
    (U.clock _ ht).hasDerivWithinAt U.maps
  apply hd.congr_deriv
  have h₀ : 0 < Entropy.timeRate n p (A (r t)) := Real.rpow_pos_of_pos ha _
  unfold stretched
  dsimp only [restrictSphere]
  apply (mul_left_cancel₀ h₀.ne')
  rw [Entropy.timeRate_speed ha (hf.2 u).1]
  field_simp
  ring

theorem smooth (hφ : Newton.Smooth φ) (F : ∀ s ∈ Ioo 0 T, Slab n p φ s z)
    (ht : t ∈ D) (ht₀ : 0 < t) : Local.SmoothOn t (supp (state A r z)) := by
  have hi := U.window.slab ht
  apply expander_smooth ht₀ hφ ((U.expands F).restrict hi)
  rw [support]
  exact reparametrize_jets (F _ ⟨U.increasing ht ht₀,(U.maps ht).2⟩).jets (U.rcont.mono hi)
    (U.mapsClosed ht) ((U.cont.comp_continuousOn U.rcont).mono hi) (fun _ _ _ => rfl)

theorem size (ha : 0 < a) (hh : ∀ s ∈ Ico 0 T, ∀ u, supp z s u ∈ Icc a b)
    (ht : t ∈ D) (u : Sphere n) : supp (state A r z) t u ∈ Icc a (R*b) := by
  rw [support,stretched]
  obtain ⟨h₁,h₂⟩ := hh _ (U.maps ht) u
  obtain ⟨h₃,h₄⟩ := U.bound _ (U.maps ht)
  exact ⟨h₁.trans (le_mul_of_one_le_left (ha.le.trans h₁) h₃),
    mul_le_mul h₄ h₂ (ha.le.trans h₁) (zero_le_one.trans (h₃.trans h₄))⟩

end Expander
end FiniteClock
end UnifiedFlow
