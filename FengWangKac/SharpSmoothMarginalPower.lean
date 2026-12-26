import FengWangKac.SharpLocalFiber
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Power moments under marginalization

On each fiber the conditional power moment is at least one by the
supporting line at unit likelihood. Zero-mass fibers require only
nonnegativity of the integrand.
-/

noncomputable section
open MeasureTheory Real
namespace FengWangKac.Sharp

variable {N k : ℕ} {F G : Configuration N → ℝ} {f : Velocity → ℝ} {p : ℝ}

theorem power_lower (h : EntropyPair F G) (hp : 1 ≤ p)
    (hi : Integrable (powerDensity F G p)) :
    1 ≤ ∫ V, powerDensity F G p V := by
  have hj := h.integrable_right.add (h.integrable_left.sub h.integrable_right |>.const_mul p)
  refine le_trans (le_of_eq ?_) (integral_mono_ae hj hi ?_)
  · rw [integral_add' h.integrable_right ((h.integrable_left.sub h.integrable_right).const_mul _),
      integral_const_mul,integral_sub' h.integrable_left h.integrable_right,h.mass,h.reference_mass]
    ring
  filter_upwards [h.nonneg,h.pos] with V hx hy
  have ht := one_add_mul_self_le_rpow_one_add (s := F V/G V-1)
    (by linarith only [div_nonneg hx hy.le]) hp
  rw [add_sub_cancel] at ht
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left ht hy.le)
  simp only [Pi.add_apply,Pi.sub_apply]
  field_simp

theorem power_marginal (h : EntropyPair F (tensorDensity f)) (hf : PositiveDensity f)
    (hk : k ≤ N) (hp : 1 ≤ p) (hi : Integrable (powerDensity F (tensorDensity f) p)) :
    Integrable (powerDensity (marginalDensity hk F) (tensorDensity f) p) ∧
    (∫ x, powerDensity (marginalDensity hk F) (tensorDensity f) p x) ≤
      ∫ V, powerDensity F (tensorDensity f) p V := by
  let e : Fin k ⊕ Fin (N-k) ≃ Fin N := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hk))
  let J := F ∘ joinBlocks e
  let W := powerDensity F (tensorDensity f) p ∘ joinBlocks e
  let H := fun x => ∫ y, W (x,y)
  have hw : Integrable W := ((measurePreserving_joinBlocks e).integrable_comp_emb
    (joinBlocks e).measurableEmbedding).mpr hi
  have hH : Integrable H := hw.integral_prod_left
  have hW : ∀ᵐ z ∂volume, 0 ≤ W z := by
    filter_upwards [(h.split hf e).nonneg] with z hz
    have ht := tensorDensity_pos hf.pos (joinBlocks e z)
    exact mul_nonneg ht.le (Real.rpow_nonneg (div_nonneg hz ht.le) _)
  have hm := h.marginal hf hk
  let Z := powerDensity (marginalDensity hk F) (tensorDensity f) p
  have hZ : ∀ᵐ x ∂volume, 0 ≤ Z x ∧ Z x ≤ H x := by
    filter_upwards [hm.nonneg, (h.split hf e).chain_rule, fiber_power h hf e hi,
      Measure.ae_ae_of_ae_prod hW] with x hx hq h₁ h₂
    have ht := tensorDensity_pos hf.pos x
    have hz : 0 ≤ Z x := mul_nonneg ht.le (Real.rpow_nonneg (div_nonneg hx ht.le) _)
    refine ⟨hz,?_⟩
    rcases hx.eq_or_lt with he | hs
    · have hp' := zero_lt_one.trans_le hp
      change 0 = marginalDensity hk F x at he
      simp only [Z,powerDensity,← he,zero_div,Real.zero_rpow hp'.ne',mul_zero]
      exact integral_nonneg_of_ae h₂
    obtain ⟨hi',_,he⟩ := h₁ hs
    exact (le_mul_of_one_le_right hz (power_lower (hq.1 hs) hp hi')).trans_eq he.symm
  have iz : Integrable Z := by
    have hm' := hm.integrable_right.aemeasurable
    refine hH.mono' (hm'.mul ((hm.integrable_left.aemeasurable.div hm').pow_const p)
      |>.aestronglyMeasurable) ?_
    filter_upwards [hZ] with x hx
    rw [Real.norm_of_nonneg hx.1]
    exact hx.2
  refine ⟨iz,(integral_mono_ae iz hH (hZ.mono fun _ hx => hx.2)).trans_eq ?_⟩
  exact (integral_prod W hw).symm.trans
    ((measurePreserving_joinBlocks e).integral_comp' (powerDensity F (tensorDensity f) p))

end FengWangKac.Sharp
