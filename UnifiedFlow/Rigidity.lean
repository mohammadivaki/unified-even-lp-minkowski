module

public import UnifiedFlow.RigidityBody
public import UnifiedFlow.RigidityBCDUniqueness

/-! # The classification used in Theorem 3

For −n−1 < p < 1 and φ = 1, apply the theorem of Brendle, Choi and
Daskalopoulos with α = 1/(1−p) to the dilated support function. -/

@[expose] public section
noncomputable section

open Set Real ConvexBody MeasureTheory
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open RadiiFlow

namespace UnifiedFlow.Rigidity

variable {n : ℕ} {h : Profile n} {p c : ℝ}

open BCD

/-- Both ranges of the exponent in the classification of shrinking solitons. -/
theorem sphere (hn : 2 ≤ n) (hp : -(n:ℝ)-1 < p) (hp' : p < 1)
    {K : ConvexBody (Ambient n)} (hK : (0 : Ambient n) ∈ interior (K : Set (Ambient n)))
    (hs : K.IsSmoothStrictlyConvex)
    (he : ∀ u : Directions n, K.gaussCurvature u = K.innerSupportFun u.val ^ (1-p)) :
    K = unitBall (n+1) := by
  let α := (1-p)⁻¹
  have ha : 1 / ((n:ℝ)+2) < α := by
    rw [one_div]
    exact (inv_lt_inv₀ (by positivity) (sub_pos.mpr hp')).mpr (by linarith)
  have he' : ∀ u : Directions n, K.gaussCurvature u = K.innerSupportFun u.val ^ α⁻¹ := by
    simpa only [α,inv_inv] using he
  rcases le_or_gt α (1/2) with hα | hα
  · exact bcd_uniqueness_unit_le_half hn ha hα hK hs he'
  · exact bcd_uniqueness_unit_gt_half hn hα hK hs he'

/-- The last step of the proof on p. 272, before fixing the volume. -/
theorem soliton_constant (hn : 2 ≤ n) (hp : -(n:ℝ)-1 < p) (hp' : p < 1)
    (hy : ∃ y : Spherical.Space n, ⇑(Spherical.Space.S n y) = h)
    (hh : Soliton n p (fun _ => 1) h c) :
    ∃ r : ℝ, 0 < r ∧ ∀ u, h u = r := by
  obtain ⟨a,ha,K,hK,hs,hval,he⟩ := unit_equation hp' hy hh
  have hB := sphere hn hp hp' hK hs he
  refine ⟨a⁻¹,inv_pos.mpr ha,fun u => ?_⟩
  have hu := hval u
  rw [hB,← supportFn_eq_innerSupportFun,supportFn_unitBall,norm_eq_of_mem_sphere] at hu
  exact eq_inv_of_mul_eq_one_right hu.symm

/-- The constant in (1-3) determines the radius before volume normalization. -/
theorem soliton_radius (hn : 2 ≤ n) (hp : -(n:ℝ)-1 < p) (hp' : p < 1)
    (hy : ∃ y : Spherical.Space n, ⇑(Spherical.Space.S n y) = h)
    (hh : Soliton n p (fun _ => 1) h c) :
    h = fun _ => c ^ ((1+(n:ℝ)-p)⁻¹) := by
  obtain ⟨r,hr,hval⟩ := soliton_constant hn hp hp' hy hh
  obtain ⟨_,_,s,hs,he⟩ := hh
  rw [funext hval] at hs he ⊢
  rw [hs.unique (HasDensity.constant le_rfl hr)] at he
  obtain ⟨u⟩ := directions_nonempty n
  have hd : 0 < 1+(n:ℝ)-p := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hr' : r ^ (1+(n:ℝ)-p) = c := by
    rw [show 1+(n:ℝ)-p = 1-p+n by ring,rpow_add hr,rpow_natCast]
    simpa only [RadiiFlow.rate,one_mul] using he u
  rw [← hr',← rpow_mul hr.le,mul_inv_cancel₀ hd.ne',rpow_one]

/-- At fixed rate the two limits agree, including for p = 0. -/
theorem soliton_unique (hn : 2 ≤ n) (hp : -(n:ℝ)-1 < p) (hp' : p < 1)
    {x y : Spherical.Space n}
    (hx : Soliton n p (fun _ => 1) (Spherical.Space.S n x) c)
    (hy : Soliton n p (fun _ => 1) (Spherical.Space.S n y) c) :
    ⇑(Spherical.Space.S n x) = ⇑(Spherical.Space.S n y) :=
  (soliton_radius hn hp hp' ⟨x,rfl⟩ hx).trans (soliton_radius hn hp hp' ⟨y,rfl⟩ hy).symm

/-- Under the volume normalization on p. 272 the limit is the unit sphere. -/
theorem unit_volume (hn : 2 ≤ n) (hp : -(n:ℝ)-1 < p) (hp' : p < 1)
    (hy : ∃ y : Spherical.Space n, ⇑(Spherical.Space.S n y) = h)
    (hh : Soliton n p (fun _ => 1) h c)
    {s : Profile n} (hs : HasDensity n h s)
    (hv : Entropy.mixed (dω n) h s = (dω n).real univ) :
    h = fun _ => 1 := by
  let _ : Nonempty (RadiiFlow.Sphere n) := directions_nonempty _
  obtain ⟨r,hr,hval⟩ := soliton_constant hn hp hp' hy hh
  rw [funext hval] at hs hv ⊢
  rw [hs.unique (HasDensity.constant le_rfl hr),Entropy.mixed,integral_const,smul_eq_mul] at hv
  have he : r ^ (n+1) = 1 ^ (n+1) := by
    rw [one_pow,pow_succ',← mul_left_cancel_iff_of_pos (Entropy.omega_pos (dω n)),mul_one]
    exact hv
  rw [pow_left_inj₀ hr.le zero_le_one (Nat.succ_ne_zero n) |>.mp he]

end UnifiedFlow.Rigidity
