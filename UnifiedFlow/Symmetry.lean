module

public import UnifiedFlow.Restart
public import RadiiFlow.Stretch
public import RadiiFlow.ReflectionGeometry

@[expose] public section
noncomputable section
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

open RadiiFlow
namespace UnifiedFlow
open Parabolic Estimates
variable {n k : ℕ} {p T : ℝ} {D : Set ℝ} {φ : Profile n} {H S : ℝ → Profile n}

def Symmetric (h : Profile n) : Prop := ∀ u, h (-u) = h u

/-- Apply the comparison proof to the support function and its reflection.
The scalar term in the normalized equation cancels in the logarithmic ratio. -/
theorem symmetric (hk : 0 < k) (hkn : k ≤ n) (hφ : ∀ u, 0 < φ u) (cp : Continuous φ)
    (F : NormalizedOn k p φ D H S) (path : Entropy.SmoothPath D H)
    (he : Symmetric φ) (hi : Symmetric (H 0)) (ht : 0 ≤ T) (hT : Icc 0 T ⊆ D) :
    Symmetric (H T) := by
  let G (t : ℝ) (u : Sphere n) := H t (-u)
  let Z (t : ℝ) (u : Sphere n) := S t (-u)
  have f := Entropy.flow_of_normalized hk hkn cp hφ path F
  have ch := f.conth.mono (prod_mono_left hT)
  have cs := f.contσ.mono (prod_mono_left hT)
  have cg : ContinuousOn G.uncurry (slab (Sphere n) T) :=
    ch.comp (f := fun q : ℝ × Sphere n => (q.1,-q.2))
      (continuous_fst.prodMk continuous_snd.neg).continuousOn (fun _ hw => ⟨hw.1,mem_univ _⟩)
  have cr : ContinuousOn (fun w : ℝ × Sphere n => rate p (φ w.2) (H w.1 w.2) (S w.1 w.2))
      (slab (Sphere n) T) :=
    ((cp.comp continuous_snd).continuousOn.fun_mul
      (ch.rpow_const (fun w hw => Or.inl (f.posh _ (hT hw.1) _).ne'))).fun_mul cs
  have hz (t) (ht : t ∈ Icc 0 T) : HasDensity k (G t) (Z t) := by
    intro u
    obtain ⟨r,hr,hr'⟩ := (F t (hT ht)).1 (-u)
    exact ⟨r,Reflection.principal_isometry (LinearIsometryEquiv.neg ℝ)
      (u := u) (h := H t) hr,hr'⟩
  have hdlog {t} (ht : t ∈ Ioc 0 T) (u : Sphere n) :
      HasDerivWithinAt (fun r => Real.log (H r u))
        (rate p (φ u) (H t u) (S t u) - RadiiFlow.eta φ (H t) (S t)) (Iio t) t := by
    obtain ⟨hp,hd⟩ := (F t (hT ⟨ht.1.le,ht.2⟩)).2 u
    have hu := hd.log hp.ne'
    rw [speed_eq _ _ _ hp,sub_div,mul_div_cancel_right₀ _ hp.ne',mul_div_cancel_left₀ _ hp.ne'] at hu
    exact hu.mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Ico_mem_nhdsLT ht.1) fun _ hx =>
        hT ⟨hx.1,hx.2.le.trans ht.2⟩)
  let A := fun w : ℝ × Sphere n => rate p (φ w.2) (H w.1 w.2) (S w.1 w.2)
  let q := 1 + (k:ℝ) - p
  obtain ⟨C,hC⟩ := (slab_compact (Sphere n) T).bddAbove_image
    (continuousOn_const.mul cr : ContinuousOn (fun w => q * A w) (slab (Sphere n) T))
  have hh (w) (hw : w ∈ slab (Sphere n) T) : 0 < H.uncurry w := f.posh _ (hT hw.1) _
  have hg (w) (hw : w ∈ slab (Sphere n) T) : 0 < G.uncurry w := f.posh _ (hT hw.1) _
  have htest : ContinuousOn (logTest C H G) (slab (Sphere n) T) :=
    ((continuous_const.mul continuous_fst).rexp.continuousOn).mul
      ((ch.log (fun w hw => (hh w hw).ne')).sub (cg.log (fun w hw => (hg w hw).ne')))
  suffices hh : ∀ s ∈ Icc 0 T, ∀ u, H s u ≤ G s u by
    intro u
    exact le_antisymm (by simpa only [G,neg_neg] using hh T (right_mem_Icc.mpr ht) (-u))
      (hh T (right_mem_Icc.mpr ht) u)
  intro s hs u
  have h0 : ∀ v, logTest C H G (0,v) ≤ 0 := by
    intro v
    have hu := ((F 0 (hT ⟨le_rfl,hs.1.trans hs.2⟩)).2 v).1
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (sub_nonpos.mpr (Real.log_le_log hu (hi v).ge))
  suffices hh' : logTest C H G (s,u) ≤ 0 by
    have hh'' := nonpos_of_mul_nonpos_right hh' (Real.exp_pos _)
    exact (Real.log_le_log_iff (hh (s,u) ⟨hs,mem_univ _⟩) (hg (s,u) ⟨hs,mem_univ _⟩)).mp
      (sub_nonpos.mp hh'')
  refine upper_barrier htest h0 ?_ (s,u) ⟨hs,mem_univ _⟩
  intro t ht v hm hv
  have ht' : t ∈ Icc 0 T := ⟨ht.1.le,ht.2⟩
  let b := rate p (φ v) (G t v) (Z t v)
  let l := Real.log (H t v) - Real.log (G t v)
  have hl : 0 < l := pos_of_mul_pos_right hv (Real.exp_pos _).le
  have ha : 0 < A (t,v) := mul_pos
    (mul_pos (hφ _) (Real.rpow_pos_of_pos ((F t (hT ht')).2 v).1 _))
    ((F t (hT ht')).1.pos hkn v)
  have hdiff : A (t,v) - b ≤ q * l * A (t,v) :=
    rate_difference ha (rate_at_max (F t (hT ht')).1 (hz t ht')
      (fun x => ((F t (hT ht')).2 x).1) (fun x => ((F t (hT ht')).2 (-x)).1)
      hφ (u := v) (fun x => le_of_mul_le_mul_left (hm x) (Real.exp_pos _)) p)
  have hb : q * A (t,v) ≤ C := hC ⟨(t,v),⟨ht',mem_univ _⟩,rfl⟩
  have hd : HasDerivWithinAt (fun r => Real.exp (-C * r))
      (Real.exp (-C*t) * -C) (Iio t) t := by
    simpa using (((hasDerivAt_id' t).const_mul (-C)).exp.hasDerivWithinAt
      (s := Iio t))
  have dl := (hdlog ht v).sub (hdlog ht (-v))
  rw [he v,sub_sub_sub_cancel_right] at dl
  refine ⟨_, hd.mul dl, ?_⟩
  change Real.exp (-C*t) * -C * l + Real.exp (-C*t) * (A (t,v) - b) ≤ 0
  rw [mul_assoc, ← mul_add]
  exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by
    linarith [mul_le_mul_of_nonneg_right hb hl.le])

theorem parity {φ s : Ambient n → ℝ} {z : ℝ → Spherical.Space n}
    (hk : 0 < k) (hkn : k ≤ n) (hφ : Newton.Smooth φ) (hφ₀ : ∀ u : Sphere n, 0 < φ u.val)
    (hD : Convex ℝ D) (h₀ : 0 ∈ D) (F : Trajectory k p φ D z)
    (he : Symmetric (restrictSphere φ)) (hs : Symmetric (restrictSphere s))
    (hi : supp z 0 = scaledInitial p φ s) (t) (ht : t ∈ D) :
    Symmetric (supp z t) := by
  refine symmetric hk hkn hφ₀ hφ.cont F.eqn ⟨z,F.cont,F.diff hφ,fun _ _ => rfl⟩ he ?_
    (F.times ht) (hD.ordConnected.out h₀ ht)
  rw [hi]
  exact fun u => congrArg (_ * ·) (hs u)

end UnifiedFlow
