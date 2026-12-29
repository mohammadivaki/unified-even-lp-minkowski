module

public import UnifiedFlow.Slices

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

/-- The auxiliary flow before the uniform curvature estimates. The
change of time from RadiiFlow.Stretch needs only the local regularity. -/
structure Started (hk : 0 < k) (p : ℝ) (φ : Ambient n → ℝ) (z : ℝ → Spherical.Space n) : Prop where
  flow : ∀ b, 0 < b → Slab k p φ b z
  evolution : Orbit.Evolution hk p (fun v => φ v.val) z

namespace Started
theorem unscale (F : Started hk p φ z)
    (hs : Smooth s) (hpos : ∀ u : Sphere n, 0 < s u.val) :
    ∃ D a r, Unscale k p φ s z D a r := by
  let _ : Nonempty (Sphere n) := directions_nonempty _
  let f := F.evolution
  let g := fun t => eta (restrictSphere φ) (supp z t) (dens k z t)
  have hc : ContinuousOn g (Ici 0) :=
    (Entropy.flow_of_normalized hk f.dim f.contφ f.posφ f.path f.motion).contc
  have he : Continuous (fun t => g (max (0:ℝ) t)) :=
    hc.comp_continuous (continuous_const.max continuous_id) (fun _ => le_max_left _ _)
  obtain ⟨b,hb,db⟩ := primitive he
  let c := RadiiFlow.factor p (restrictSphere φ) (restrictSphere s)
  have hp : 0 < c := Entropy.scale_pos _ f.contφ f.posφ hs.cont hpos _
  let A := fun t => c⁻¹ * Real.exp (b t)
  have hA t : 0 < A t := mul_pos (inv_pos.mpr hp) (Real.exp_pos _)
  have ca : Continuous A := continuous_const.mul (continuous_iff_continuousAt.mpr
    (fun t => (db t).exp.continuousAt))
  obtain ⟨D,r,hD,h0,hr,hi,hd⟩ := inverse_clock
    (show Continuous (fun t => Entropy.timeRate k p (A t)) from ca.rpow_const
      (fun t => Or.inl (hA t).ne')) (fun t => Real.rpow_pos_of_pos (hA t) _)
  refine ⟨D,A,r,hD,h0,hr,hi,hd,by simp [A,hb,c],hA,fun t ht => ?_⟩
  apply ((db t).exp.const_mul c⁻¹).congr_deriv
  simp only [A,max_eq_right (show 0 ≤ t from ht),g,mul_assoc]

theorem eta_bound (F : Started hk p φ z) :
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

variable (U : Unscale k p φ s z D a r)
include U

theorem growth_lower (F : Started hk p φ z) :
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

theorem unbounded (F : Started hk p φ z) {x : ℝ} (hx : 0 < x)
    (h : ∀ t, 0 ≤ t → ∀ u, x ≤ supp z t u) :
    ∀ M : ℝ, ∃ t ∈ D, ∀ u, M < stretched a r (supp z) t u := by
  obtain ⟨c,hc,h₁⟩ := growth_lower U F
  intro M
  obtain ⟨τ,hτ,ht⟩ := exists_gt (max (0:ℝ) (M / x / c)) |>.imp fun τ h => max_lt_iff.mp h
  have hτ' : τ ∈ r '' D := by rw [U.range]; exact hτ.le
  obtain ⟨t,ht',rfl⟩ := hτ'
  refine ⟨t,ht',fun u => ?_⟩
  have hm := (div_lt_iff₀ hx).mp ((div_lt_iff₀ hc).mp ht)
  have he : r t*c ≤ a (r t) := by linarith [h₁ _ hτ.le,U.pos 0]
  exact hm.trans_le (mul_le_mul he (h _ hτ.le u) hx.le (U.pos _).le)

theorem expands (F : Started hk p φ z) :
    ExpandsOn k p (restrictSphere φ) D (stretched a r (supp z))
      (stretched (fun t => a t ^ k) r (dens k z)) := by
  intro t ht
  have ha := U.pos (r t)
  have hr := U.maps ht
  have hf := (Trajectory.global F.flow).eqn _ hr
  refine ⟨hf.1.scale ha,fun u => ⟨mul_pos ha (hf.2 u).1,?_⟩⟩
  have hd := (((U.growth _ hr).hasDerivWithinAt).mul (hf.2 u).2).comp t
    (U.clock _ ht).hasDerivWithinAt U.maps
  apply hd.congr_deriv
  have h₀ : 0 < Entropy.timeRate k p (a (r t)) := Real.rpow_pos_of_pos ha _
  unfold stretched
  dsimp only [restrictSphere]
  apply (mul_left_cancel₀ h₀.ne')
  rw [Entropy.timeRate_speed ha (hf.2 u).1]
  field_simp
  ring

theorem smooth (F : Started hk p φ z) (hφ : Smooth φ)
    (h : T ∈ D) (hT : 0 < T) : Local.SmoothOn T (stretched a r (supp z)) := by
  have hi := (U.domain.slab h).2
  have hr : 0 < r T := U.zero ▸ U.mono U.domain.initial h hT
  have hm : MapsTo r (Icc 0 T) (Icc 0 (r T)) :=
    fun t ht => ⟨U.maps (hi ht),U.mono.monotoneOn (hi ht) h ht.2⟩
  apply expander_smooth hT hφ ((expands U F).restrict hi)
  exact reparametrize_jets (F.flow _ hr).jets (U.inverse_cont.mono hi) hm
    ((U.cont.comp U.inverse_cont U.maps).mono hi) (fun _ _ _ => rfl)

theorem joint (F : Started hk p φ z) :
    ContinuousOn (stretched a r (supp z)).uncurry (D ×ˢ univ) ∧
    ContinuousOn (stretched (fun t => a t ^ k) r (dens k z)).uncurry (D ×ˢ univ) := by
  have hf := F.evolution
  have hj := hf.path.joint hk hf.dim (σ := dens k z) (fun t ht => (hf.motion t ht).1)
  have hc : ContinuousOn (fun q : ℝ × Sphere n => r q.1) (D ×ˢ univ) :=
    U.inverse_cont.comp continuous_fst.continuousOn (fun _ hx => hx.1)
  have hm : MapsTo (fun q : ℝ × Sphere n => (r q.1,q.2)) (D ×ˢ univ) (Ici 0 ×ˢ univ) :=
    fun _ hx => ⟨U.maps hx.1,hx.2⟩
  have ha := U.cont.comp hc (fun _ hx => U.maps hx.1)
  exact ⟨ha.mul (hj.1.comp (hc.prodMk continuous_snd.continuousOn) hm),
    (ha.pow k).mul (hj.2.comp (hc.prodMk continuous_snd.continuousOn) hm)⟩

end Started
end UnifiedFlow
