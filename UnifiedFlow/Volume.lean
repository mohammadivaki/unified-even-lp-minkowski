module

public import RadiiFlow.SurfaceLimit
public import RadiiFlow.Normalization

@[expose] public section
noncomputable section
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

open RadiiFlow
namespace UnifiedFlow
open Introduction ConvexBody RadiiFlow.Entropy
variable {n : ℕ} {h σ φ : Profile n} {a c p : ℝ} {hn : 0 < n}
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000

/-- Euclidean volume of the convex body with support function h. -/
def V (h : Profile n) : ℝ := MeasureTheory.volume.real (Approximation.body h)

def ball (n : ℕ) : ℝ :=
  MeasureTheory.volume.real (Metric.closedBall (0 : Ambient n) 1)

theorem ball_eq (n : ℕ) : V (n := n) (fun _ => 1) = ball n := by
  have he : Approximation.body (fun _ : Sphere n => (1 : ℝ)) =
      Metric.closedBall (0 : Ambient n) 1 := by
    ext x
    rw [Metric.mem_closedBall,dist_zero_right]
    refine ⟨fun h => Approximation.body_norm_bound h zero_le_one (fun _ => le_rfl),?_⟩
    intro hx u
    apply (real_inner_le_norm x u.val).trans
    rwa [show ‖u.val‖ = 1 by simp,mul_one]
  rw [V,he,ball]

/-- The area measure formula with k = n. -/
theorem integral_volume (hy : ∃ y : Spherical.Space n, ⇑(Spherical.Space.S n y) = h)
    (hp : ∀ u, 0 < h u) (hs : HasDensity n h σ) :
    (n + 1 : ℝ) * V h = mixed (dω n) h σ := by
  obtain ⟨B,hB,rfl,rfl⟩ := support_of_profile hy hp hs
  have he := mixed_formula (le_refl n) hB hB
  rw [mixedQuermassintegral_self,Nat.sub_self,quermassintegralMixed_zero (by omega)] at he
  change _ * MeasureTheory.volume.real (supportBody B : Set (Ambient n)) = _
  rw [he,mul_inv_cancel_left₀ (by positivity : (n : ℝ) + 1 ≠ 0)]

theorem ball_pos (n : ℕ) : 0 < ball n := by
  unfold ball
  exact ENNReal.toReal_pos (Metric.measure_closedBall_pos _ _ zero_lt_one).ne' measure_closedBall_lt_top.ne

theorem V_scale {x : Spherical.Space n} (hp : ∀ u, 0 < Spherical.Space.S n x u)
    (hs : HasDensity n (Spherical.Space.S n x) σ) (ha : 0 < a) :
    V (fun u => a * Spherical.Space.S n x u) = a ^ (n+1) * V (Spherical.Space.S n x) := by
  apply mul_left_cancel₀ (show (n:ℝ)+1 ≠ 0 by positivity)
  have he : ⇑(Spherical.Space.S n (a • x)) = fun u => a * Spherical.Space.S n x u := by
    rw [map_smul]; rfl
  rw [integral_volume ⟨a • x,he⟩ (fun u => mul_pos ha (hp u)) (hs.scale ha),
    mixed_scale,← integral_volume ⟨x,rfl⟩ hp hs,pow_succ]
  ring

def dilation (h : Profile n) : ℝ :=
  (ball n / V h) ^ (((n:ℝ)+1)⁻¹)

theorem dilation_pos (hp : 0 < V h) : 0 < dilation h :=
  Real.rpow_pos_of_pos (div_pos (ball_pos _) hp) _

theorem dilation_pow (hp : 0 < V h) : dilation h ^ (n+1) * V h = ball n := by
  rw [dilation,← Real.rpow_natCast,Nat.cast_add,Nat.cast_one,Real.rpow_inv_rpow
    (div_pos (ball_pos n) hp).le (by positivity),div_mul_cancel₀ _ hp.ne']

theorem dilation_scale {x : Spherical.Space n} (hp : ∀ u, 0 < Spherical.Space.S n x u)
    (hs : HasDensity n (Spherical.Space.S n x) σ) (hv : 0 < V (Spherical.Space.S n x))
    (ha : 0 < a) :
    dilation (fun u => a * Spherical.Space.S n x u) * a = dilation (Spherical.Space.S n x) := by
  have he := V_scale hp hs ha
  have ht : 0 < V (fun u => a * Spherical.Space.S n x u) := he.symm ▸ (mul_pos (pow_pos ha (n+1)) hv)
  apply (pow_left_inj₀ (mul_pos (dilation_pos ht) ha).le (dilation_pos hv).le
    (by omega : n+1 ≠ 0)).mp
  apply mul_right_cancel₀ hv.ne'
  rw [mul_pow,mul_assoc,← he,dilation_pow ht,dilation_pow hv]

theorem scale_soliton (hs : Soliton n p φ h c) (ha : 0 < a) :
    Soliton n p φ (fun u => a * h u) (a ^ (1+(n:ℝ)-p) * c) := by
  obtain ⟨h₀,hc,σ,hσ,he⟩ := hs
  refine ⟨fun u => mul_pos ha (h₀ u),mul_pos (Real.rpow_pos_of_pos ha _) hc,
    _,hσ.scale ha,fun u => ?_⟩
  rw [rate_scale ha (h₀ u),he]

open RadiiFlow.Orbit
variable {Y : Set (Spherical.Space n)} {x : Spherical.Space n}

theorem V_pos (H : (Model n hn).Bounds Y) (hx : x ∈ closure Y) :
    0 < V (Spherical.Space.S n x) := by
  let : Nonempty (Sphere n) := directions_nonempty _
  obtain ⟨hp,hs⟩ := data H hx
  have he := integral_volume ⟨x,rfl⟩ hp hs
  have hc : Continuous (density (Model n hn) x) :=
    ((Model n hn).P x).continuous.div_const _
  exact pos_of_mul_pos_right (he.symm ▸ mixed_pos (dω n) ((Model n hn).S x).continuous
    hp hc (hs.pos le_rfl) : 0 < ((n:ℝ)+1) * V (Spherical.Space.S n x)) (by positivity)

theorem V_cont (H : (Model n hn).Bounds Y) :
    ContinuousOn (fun x => V (Spherical.Space.S n x)) (closure Y) := by
  apply ((volume_cont (Model n hn) (closure Y)).div_const ((n:ℝ)+1)).congr
  intro x hx
  obtain ⟨hp,hs⟩ := data H hx
  exact (eq_div_iff (by positivity : (n:ℝ)+1 ≠ 0)).mpr
    ((mul_comm _ _).trans (integral_volume ⟨x,rfl⟩ hp hs))

theorem dilation_cont (H : (Model n hn).Bounds Y) :
    ContinuousOn (fun x => dilation (Spherical.Space.S n x)) (closure Y) := by
  exact (continuousOn_const.div (V_cont H) (fun _ hx => (V_pos H hx).ne')).rpow_const
    (fun _ hx => Or.inl (div_pos (ball_pos _) (V_pos H hx)).ne')

def normalized (h : C(Sphere n,ℝ)) : C(Sphere n,ℝ) := dilation h • h

theorem normalized_volume (H : (Model n hn).Bounds Y) (hx : x ∈ closure Y) :
    V (normalized (Spherical.Space.S n x)) = ball n := by
  obtain ⟨hp,hs⟩ := data H hx
  exact (V_scale (x := x) hp hs (dilation_pos (V_pos H hx))).trans (dilation_pow (V_pos H hx))

end UnifiedFlow

