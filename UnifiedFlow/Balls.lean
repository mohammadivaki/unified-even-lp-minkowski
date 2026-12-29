module

public import RadiiFlow.SurfaceLimit

@[expose] public section
noncomputable section
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

open RadiiFlow
namespace UnifiedFlow
open Estimates Motion
variable {n k : ℕ} {p T : ℝ} {D : Set ℝ} {φ ψ : Profile n} {H G S Z : ℝ → Profile n}
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 150000

/-- Scalar comparison with two ordered speed factors. This is the proof
of RadiiFlow.ExpandsOn.compare with the extra inequality at contact. -/
theorem compare (hkn : k ≤ n) (hφ : ∀ u, 0 < φ u)
    (hle : ∀ u, φ u ≤ ψ u)
    (F : ExpandsOn k p φ (Icc 0 T) H S)
    (D : ExpandsOn k p ψ (Icc 0 T) G Z)
    (ch : ContinuousOn H.uncurry (slab (Sphere n) T))
    (cg : ContinuousOn G.uncurry (slab (Sphere n) T))
    (cr : ContinuousOn (fun w : ℝ × Sphere n => rate p (φ w.2) (H w.1 w.2) (S w.1 w.2))
      (slab (Sphere n) T))
    (hi : ∀ u, H 0 u ≤ G 0 u) :
    ∀ t ∈ Icc 0 T, ∀ u, H t u ≤ G t u := by
  let A := fun w : ℝ × Sphere n => rate p (φ w.2) (H w.1 w.2) (S w.1 w.2)
  let q := 1 + (k:ℝ) - p
  obtain ⟨C,hC⟩ := (slab_compact (Sphere n) T).bddAbove_image
    (continuousOn_const.mul cr : ContinuousOn (fun w => q * A w) (slab (Sphere n) T))
  have hh (w) (hw : w ∈ slab (Sphere n) T) : 0 < H.uncurry w := ((F _ hw.1).2 w.2).1
  have hg (w) (hw : w ∈ slab (Sphere n) T) : 0 < G.uncurry w := ((D _ hw.1).2 w.2).1
  have htest : ContinuousOn (logTest C H G) (slab (Sphere n) T) :=
    ((continuous_const.mul continuous_fst).rexp.continuousOn).mul
      ((ch.log (fun w hw => (hh w hw).ne')).sub (cg.log (fun w hw => (hg w hw).ne')))
  intro s hs u
  have h0 : ∀ v, logTest C H G (0,v) ≤ 0 := by
    intro v
    have hu := ((F 0 ⟨le_rfl,hs.1.trans hs.2⟩).2 v).1
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (sub_nonpos.mpr (Real.log_le_log hu (hi v)))
  suffices hh' : logTest C H G (s,u) ≤ 0 by
    have hh'' := nonpos_of_mul_nonpos_right hh' (Real.exp_pos _)
    exact (Real.log_le_log_iff ((F s hs).2 u).1 ((D s hs).2 u).1).mp
      (sub_nonpos.mp hh'')
  refine upper_barrier htest h0 ?_ (s,u) ⟨hs,mem_univ _⟩
  intro t ht v hm hv
  have ht' : t ∈ Icc 0 T := ⟨ht.1.le,ht.2⟩
  let b := rate p (ψ v) (G t v) (Z t v)
  let l := Real.log (H t v) - Real.log (G t v)
  have hl : 0 < l := pos_of_mul_pos_right hv (Real.exp_pos _).le
  have ha : 0 < A (t,v) := mul_pos
    (mul_pos (hφ _) (Real.rpow_pos_of_pos ((F t ht').2 v).1 _))
    ((F t ht').1.pos hkn v)
  have hdiff : A (t,v) - b ≤ q * l * A (t,v) :=
    rate_difference ha ((rate_at_max (F t ht').1 (D t ht').1
      (fun x => ((F t ht').2 x).1) (fun x => ((D t ht').2 x).1)
      hφ (u := v) (fun x => le_of_mul_le_mul_left (hm x) (Real.exp_pos _)) p).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hle v)
          (Real.rpow_pos_of_pos ((D t ht').2 v).1 _).le) ((D t ht').1.pos hkn v).le)
          (Real.exp_pos _).le))
  have hb : q * A (t,v) ≤ C := hC ⟨(t,v),⟨ht',mem_univ _⟩,rfl⟩
  have hd : HasDerivWithinAt (fun r => Real.exp (-C * r))
      (Real.exp (-C*t) * -C) (Iio t) t := by
    simpa using (((hasDerivAt_id' t).const_mul (-C)).exp.hasDerivWithinAt
      (s := Iio t))
  refine ⟨_, hd.mul ((F.log_derivative ht v).sub (D.log_derivative ht v)), ?_⟩
  change Real.exp (-C*t) * -C * l + Real.exp (-C*t) * (A (t,v) - b) ≤ 0
  rw [mul_assoc, ← mul_add]
  exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by
    linarith [mul_le_mul_of_nonneg_right hb hl.le])

variable {q x b : ℝ}

/-- The radius in Proposition 9 with q = p − n − 1. -/
def radius (q x b t : ℝ) :=
  if q = 0 then Real.exp (t*b)*x else (x^q + t*q*b) ^ q⁻¹

theorem radius_zero (hx : 0 < x) : radius q x b 0 = x := by
  by_cases h : q = 0
  · simp [radius,h]
  simp [radius,h,Real.rpow_rpow_inv hx.le h]

theorem radius_pos (hx : 0 < x) {t : ℝ} (ht : 0 < x^q + t*q*b) :
    0 < radius q x b t := by
  unfold radius
  split
  · exact mul_pos (Real.exp_pos _) hx
  exact Real.rpow_pos_of_pos ht _

theorem radius_deriv (_hx : 0 < x) {t : ℝ} (ht : 0 < x^q + t*q*b) :
    HasDerivAt (radius q x b) (b * radius q x b t ^ (1-q)) t := by
  unfold radius
  by_cases h : q = 0
  · subst q
    simp only [ite_true,sub_zero,Real.rpow_one]
    convert (((hasDerivAt_id' t).mul_const b).exp.mul_const x) using 1
    ring
  have hd := ((((hasDerivAt_id' t).mul_const q).mul_const b).const_add (x ^ q)).rpow_const
    (p:=q⁻¹) (Or.inl ht.ne')
  simp only [ite_eq_right h]
  apply hd.congr_deriv
  rw [← Real.rpow_mul ht.le,show q⁻¹ * (1-q) = q⁻¹-1 by field_simp]
  field_simp

theorem round_flow (hx : 0 < x)
    (ht : ∀ t ∈ Icc 0 T, 0 < x^q + t*q*b) (hq : q = p-(n:ℝ)-1) :
    ExpandsOn n p (fun _ : Sphere n => b) (Icc 0 T)
      (fun t _ => radius q x b t) (fun t _ => radius q x b t ^ n) := by
  intro t h
  have hr := radius_pos hx (ht t h)
  refine ⟨HasDensity.constant le_rfl hr,fun _ => ⟨hr,?_⟩⟩
  apply (radius_deriv hx (ht t h)).hasDerivWithinAt.congr_deriv
  rw [RadiiFlow.speed,show 1-q = 2-p+n by rw [hq]; ring,Real.rpow_add hr,Real.rpow_natCast,mul_assoc]


theorem radius_cont (hx : 0 < x)
    (ht : ∀ t ∈ Icc 0 T, 0 < x^q + t*q*b) :
    ContinuousOn (radius q x b) (Icc 0 T) :=
  fun t h => (radius_deriv hx (ht t h)).continuousAt.continuousWithinAt

theorem inner_ball (hφ : ∀ u, b ≤ φ u) (hb : 0 < b) (hx : 0 < x)
    (hf : ExpandsOn n p φ D H S) (ch : ContinuousOn H.uncurry (D ×ˢ univ))
    (h₀ : ∀ u, x ≤ H 0 u) (hD : Lifetime D) (hT : T ∈ D)
    (ht : ∀ t ∈ Icc 0 T, 0 < x^q + t*q*b) (hq : q = p-(n:ℝ)-1) :
    ∀ u, radius q x b T ≤ H T u := by
  obtain ⟨hT',hs⟩ := hD.slab hT
  have h := round_flow hx ht hq
  have hr : ContinuousOn (fun w : ℝ × Sphere n => radius q x b w.1) (slab (Sphere n) T) :=
    (radius_cont hx ht).comp continuous_fst.continuousOn (fun _ hw => hw.1)
  have f : ExpandsOn n p φ (Icc 0 T) H S := by
    intro t h
    obtain ⟨hd,h'⟩ := hf t (hs h)
    exact ⟨hd,fun u => ⟨(h' u).1,(h' u).2.mono hs⟩⟩
  exact compare le_rfl (fun _ => hb) hφ h f hr (ch.mono (prod_mono_left hs))
    (h.rate_cont continuous_const hr (hr.pow n)) (by simpa only [radius_zero hx] using h₀)
    T (right_mem_Icc.mpr hT')

theorem outer_ball (hφ : ∀ u, φ u ≤ b) (hp : ∀ u, 0 < φ u) (cp : Continuous φ)
    (hx : 0 < x) (hf : ExpandsOn n p φ D H S) (ch : ContinuousOn H.uncurry (D ×ˢ univ))
    (cs : ContinuousOn S.uncurry (D ×ˢ univ))
    (h₀ : ∀ u, H 0 u ≤ x) (hD : Lifetime D) (hT : T ∈ D)
    (ht : ∀ t ∈ Icc 0 T, 0 < x^q + t*q*b) (hq : q = p-(n:ℝ)-1) :
    ∀ u, H T u ≤ radius q x b T := by
  obtain ⟨hT',hs⟩ := hD.slab hT
  have h := round_flow hx ht hq
  have hr : ContinuousOn (fun w : ℝ × Sphere n => radius q x b w.1) (slab (Sphere n) T) :=
    (radius_cont hx ht).comp continuous_fst.continuousOn (fun _ hw => hw.1)
  have f : ExpandsOn n p φ (Icc 0 T) H S := by
    intro t h
    obtain ⟨hd,h'⟩ := hf t (hs h)
    exact ⟨hd,fun u => ⟨(h' u).1,(h' u).2.mono hs⟩⟩
  have hh := ch.mono (prod_mono_left hs)
  exact compare le_rfl hp hφ f h hh hr (f.rate_cont cp hh (cs.mono (prod_mono_left hs)))
    (by simpa only [radius_zero hx] using h₀) T (right_mem_Icc.mpr hT')

end UnifiedFlow
