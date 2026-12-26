import FengWangKac.KacFisherPropagationEnergy
import Mathlib.Analysis.Calculus.BumpFunction.Convolution

/-!
# Integration along a relative slice

Insert a unit-mass factor in the redundant relative coordinate and
translate the configuration by an opposite pair displacement. This
gives disintegration by ordinary translations and Fubini, without
selecting an enumeration of the other particles.
-/

noncomputable section
open MeasureTheory Real
open scoped ContDiff

namespace FengWangKac.KacFisherPropagation

variable {N : ℕ} {i j : Fin N} {F G : Configuration N → ℝ}

private def bump : ContDiffBump (0 : Velocity) where
  rIn := 1
  rOut := 2
  rIn_pos := one_pos
  rIn_lt_rOut := one_lt_two

private def inserted (i j : Fin N) (F : Configuration N → ℝ) (V : Configuration N)
    (z : Velocity) := bump.normed volume (relative i j V) * F (V + spread i j z)

private theorem inserted_integrable (hij : i ≠ j) (hc : Continuous F) (hk : HasCompactSupport F) :
    Integrable (Function.uncurry (inserted i j F)) (volume.prod volume) := by
  let β := bump.normed volume
  have hb : Continuous β := (bump.contDiff_normed (n := 1)).continuous
  have hK : HasCompactSupport β := bump.hasCompactSupport_normed
  have hcont : Continuous (Function.uncurry (inserted i j F)) :=
    (hb.comp ((relative i j).continuous.comp continuous_fst)).mul
      (hc.comp (continuous_fst.add ((spread i j).continuous.comp continuous_snd)))
  let B := fun z : Configuration N × Velocity =>
    (replacePair i j z.1 z.2,relative i j z.1 - z.2)
  have hB : Continuous B := (replacePair_smooth i j).continuous.prodMk
    (((relative i j).continuous.comp continuous_fst).sub continuous_snd)
  refine hcont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact ((hk.isCompact.prod hK.isCompact).image hB) ?_)
  rintro ⟨V,z⟩ h
  change β (relative i j V) * F (V + spread i j z) ≠ 0 at h
  refine ⟨(V + spread i j z,relative i j V),
    ⟨subset_tsupport F (right_ne_zero_of_mul h),subset_tsupport β (left_ne_zero_of_mul h)⟩,?_⟩
  simp only [B,replacePair,map_add,relative_spread hij,add_sub_cancel_left,
    sub_add_cancel_left,map_neg,add_neg_cancel_right]

private theorem inserted_inner (i j : Fin N) (F : Configuration N → ℝ) (V : Configuration N) :
    (∫ z, inserted i j F V z) =
      bump.normed volume (relative i j V) * ∫ r, slice i j F V r := by
  unfold inserted slice replacePair
  rw [integral_const_mul,integral_sub_right_eq_self
    (f := fun z => F (V + spread i j z)) (relative i j V)]

private theorem inserted_outer (hij : i ≠ j) (F : Configuration N → ℝ) (z : Velocity) :
    (∫ V, inserted i j F V z) = ∫ W, bump.normed volume (relative i j W - z) * F W := by
  rw [← integral_add_right_eq_self (μ := volume)
    (f := fun W => bump.normed volume (relative i j W - z) * F W) (spread i j z)]
  simp only [map_add,relative_spread hij,add_sub_cancel_right,inserted]

private theorem integral_slice (hij : i ≠ j) (hc : Continuous F) (hk : HasCompactSupport F) :
    Integrable (fun V => bump.normed volume (relative i j V) * ∫ r, slice i j F V r) ∧
    (∫ V, bump.normed volume (relative i j V) * ∫ r, slice i j F V r) = ∫ V, F V := by
  have hi := inserted_integrable hij hc hk
  have he : (fun V => bump.normed volume (relative i j V) * ∫ r, slice i j F V r) =
      fun V => ∫ z, inserted i j F V z := funext fun V => (inserted_inner i j F V).symm
  rw [he]
  refine ⟨hi.integral_prod_left,?_⟩
  rw [integral_integral_swap hi]
  simp_rw [inserted_outer hij F]
  have hj : Integrable (fun p : Velocity × Configuration N =>
      bump.normed volume (relative i j p.2 - p.1) * F p.2) (volume.prod volume) := by
    have hm : Continuous (fun p : Velocity × Configuration N =>
        bump.normed volume (relative i j p.2 - p.1) * F p.2) :=
      ((bump.contDiff_normed (n := 1)).continuous.comp
        (((relative i j).continuous.comp continuous_snd).sub continuous_fst)).mul
        (hc.comp continuous_snd)
    have hkβ : HasCompactSupport (bump.normed volume) := bump.hasCompactSupport_normed
    let T := fun p : Configuration N × Velocity => (relative i j p.1 - p.2,p.1)
    have ht : Continuous T :=
      (((relative i j).continuous.comp continuous_fst).sub continuous_snd).prodMk continuous_fst
    refine hm.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact
        ((hk.isCompact.prod hkβ.isCompact).image ht) ?_)
    rintro ⟨z,V⟩ h
    change bump.normed volume (relative i j V - z) * F V ≠ 0 at h
    exact ⟨(V,relative i j V - z),⟨subset_tsupport F (right_ne_zero_of_mul h),
      subset_tsupport _ (left_ne_zero_of_mul h)⟩,by simp [T]⟩
  rw [integral_integral_swap hj]
  simp_rw [integral_mul_const,integral_sub_left_eq_self,bump.integral_normed,one_mul]

theorem integral_le_of_slice (hij : i ≠ j) (hf : Continuous F) (hk : HasCompactSupport F)
    (hg : Continuous G) (hl : HasCompactSupport G)
    (hle : ∀ V, (∫ r, slice i j F V r) ≤ ∫ r, slice i j G V r) :
    (∫ V, F V) ≤ ∫ V, G V := by
  obtain ⟨hi,he⟩ := integral_slice hij hf hk
  obtain ⟨hj,he'⟩ := integral_slice hij hg hl
  rw [← he,← he']
  exact integral_mono hi hj fun V => mul_le_mul_of_nonneg_left (hle V) (bump.nonneg_normed _)

end FengWangKac.KacFisherPropagation
