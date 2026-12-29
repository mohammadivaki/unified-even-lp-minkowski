module

public import RadiiFlow.Basic
public import PaperLib.Geometry.Convex.MixedVolume.AleksandrovFenchel
public import PaperLib.Geometry.Convex.MixedVolume.MixedAreaMeasure

/-! # The first mixed volume in the proof of §4.1

The ambient dimension in Ivaki (2016) is n+1 here. We use the surface
area measure to write V₁(K,L) with the normalization V₁(K,K) = V(K).
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory ConvexBody
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow

namespace UnifiedFlow.Image

variable {n : ℕ} {K L : ConvexBody (Ambient n)}

def vol (K : ConvexBody (Ambient n)) : ℝ := volume.real (K : Set (Ambient n))

def mix (K L : ConvexBody (Ambient n)) : ℝ :=
  (∫ u : Sphere n, L.innerSupportFun u.val ∂areaMeasure n K) / ((n:ℝ)+1)

theorem mix_eq (K L : ConvexBody (Ambient n)) :
    mix K L = mixedQuermassintegral 0 K L := by
  have h := mixedQuermassintegral_eq_inv_mul_integral_areaMeasure (i:=n+1)
    (Nat.succ_pos n) le_rfl K L
  rw [Nat.sub_self,Nat.cast_succ] at h
  rw [mix,h,div_eq_inv_mul,Nat.add_sub_cancel]

theorem mix_self (K : ConvexBody (Ambient n)) : mix K K = vol K := by
  rw [mix_eq,mixedQuermassintegral_self,quermassintegralMixed_zero (Nat.succ_pos n),vol]

theorem mix_nonneg (K L : ConvexBody (Ambient n)) : 0 ≤ mix K L := by
  rw [mix_eq]
  exact mixedQuermassintegral_nonneg _ _ _

theorem mix_pos (hK : (interior (K : Set (Ambient n))).Nonempty)
    (hL : (interior (L : Set (Ambient n))).Nonempty) : 0 < mix K L := by
  rw [mix_eq]
  exact mixedQuermassintegral_pos_of_nonempty_interior _ hK hL

theorem vol_pos (hK : (interior (K : Set (Ambient n))).Nonempty) : 0 < vol K :=
  (mix_pos hK hK).trans_eq (mix_self K)

theorem continuous_mix :
    Continuous (fun z : ConvexBody (Ambient n) × ConvexBody (Ambient n) => mix z.1 z.2) := by
  simp_rw [mix_eq,mixedQuermassintegral_def]
  apply ConvexBody.continuous_mixedVolume.comp
  apply continuous_pi
  intro i
  split_ifs
  · exact continuous_fst
  · exact continuous_snd
  · exact continuous_const

theorem continuous_vol : Continuous (vol (n:=n)) := ConvexBody.continuous_volume_real

theorem mix_translate (x y : Ambient n) (K L : ConvexBody (Ambient n)) :
    mix (x +ᵥ K) (y +ᵥ L) = mix K L := by
  rw [mix_eq,mix_eq,mixedQuermassintegral_vadd]

theorem mix_smul_right {d : ℝ} (hd : 0 ≤ d) (K L : ConvexBody (Ambient n)) :
    mix K (d • L) = d * mix K L := by
  rw [mix_eq,mix_eq,mixedQuermassintegral_smul_right (Nat.succ_pos n) hd]

theorem minkowski (hn : 0 < n) (K L : ConvexBody (Ambient n)) :
    vol K ^ n * vol L ≤ mix K L ^ (n+1) := by
  have h := quermassintegralMixed_genMinkowski (n:=n+1) (i:=n+1) (by omega) le_rfl K L
  rw [Nat.sub_self,quermassintegralMixed_zero (Nat.succ_pos n),
    quermassintegralMixed_zero (Nat.succ_pos n)] at h
  rw [mix_eq]
  exact h

theorem minkowski_eq_iff (hn : 0 < n) (hK : (interior (K : Set (Ambient n))).Nonempty)
    (hL : (interior (L : Set (Ambient n))).Nonempty) :
    mix K L ^ (n+1) = vol K ^ n * vol L ↔
      ∃ (d : ℝ) (x : Ambient n), 0 < d ∧ L = x +ᵥ (d • K) := by
  have h := quermassintegralMixed_genMinkowski_eq_iff (n:=n+1) (i:=n+1)
    (by omega) le_rfl hK hL
  rw [Nat.sub_self,quermassintegralMixed_zero (Nat.succ_pos n),
    quermassintegralMixed_zero (Nat.succ_pos n),PaperLib.Convex.isHomotheticSet_comm,
    ConvexBody.isHomotheticSet_coe_iff] at h
  rw [mix_eq]
  exact h

theorem translate_of_eq (hn : 0 < n) (hK : (interior (K : Set (Ambient n))).Nonempty)
    (hL : (interior (L : Set (Ambient n))).Nonempty)
    (hv : vol K = vol L) (hm : mix K L = vol K) :
    ∃ x : Ambient n, L = x +ᵥ K := by
  obtain ⟨d,x,hd,he⟩ := (minkowski_eq_iff hn hK hL).mp (by rw [hm,← hv,pow_succ])
  have ht := mix_translate 0 x K (d • K)
  rw [zero_vadd,← he,hm,mix_smul_right hd.le,mix_self] at ht
  have hd' : d = 1 := mul_right_cancel₀ (vol_pos hK).ne' (ht.symm.trans (one_mul _).symm)
  exact ⟨x,by rw [he,hd',one_smul]⟩

/-- The numerical comparison of the two mixed volumes. -/
theorem compare_pow {u v w : ℝ} (hn : 0 < n) (hu : 0 ≤ u) (hv : 0 < v) (hw : 0 ≤ w)
    (h₁ : u ^ n * v ≤ v ^ (n+1)) (h₂ : v ^ n * u ≤ w ^ (n+1)) :
    u ≤ v ∧ u ≤ w := by
  rw [pow_succ] at h₁
  have h := le_of_mul_le_mul_right h₁ hv
  refine ⟨le_of_pow_le_pow_left₀ hn.ne' hv.le h,le_of_pow_le_pow_left₀ (Nat.succ_ne_zero n) hw ?_⟩
  rw [pow_succ u]
  exact (mul_le_mul_of_nonneg_right h hu).trans h₂

/-- Apply the two Minkowski inequalities with J the curvature image of K. -/
theorem compare_mix {J : ConvexBody (Ambient n)} (hn : 0 < n)
    (hJ : (interior (J : Set (Ambient n))).Nonempty)
    (hK : (interior (K : Set (Ambient n))).Nonempty) (hm : mix J K = vol K) :
    vol J ≤ vol K ∧ vol J ≤ mix K J := by
  have h := minkowski hn J K
  rw [hm] at h
  exact compare_pow hn (vol_pos hJ).le (vol_pos hK) (mix_nonneg K J) h (minkowski hn K J)

theorem equal_vol {J : ConvexBody (Ambient n)} (hn : 0 < n)
    (hJ : (interior (J : Set (Ambient n))).Nonempty)
    (hK : (interior (K : Set (Ambient n))).Nonempty) (hm : mix J K = vol K)
    (hm' : mix K J = vol J) :
    vol J = vol K :=
  le_antisymm (compare_mix hn hJ hK hm).1 (compare_mix hn hK hJ hm').1

end UnifiedFlow.Image
