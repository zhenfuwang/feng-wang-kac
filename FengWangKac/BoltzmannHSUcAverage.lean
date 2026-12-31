import FengWangKac.BoltzmannHSUcThrough
import FengWangKac.BoltzmannHSUcData

/-! # Averaging the maximum inequality over the collision partner -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Appendix.ClassicalUpgrade
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {v w x y z ξ η ξ' η' : Velocity} {f g : Velocity → ℝ}
variable {u : ℝ → Velocity → ℝ} {H J : ℝ → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ} {b : Angular} {X : Spin}
variable {p q p' q' : ℝ}

open Decay

def bulk (γ : ℝ) := 2 * momentCost γ 1 polynomialMass

theorem bulk_nonneg (γ : ℝ) : 0 ≤ bulk γ :=
  mul_nonneg zero_le_two (momentCost_nonneg γ zero_le_one polynomialMass_nonneg)

theorem size_moment (hγ : VerySoft γ) (v : Velocity) :
    Expected (spinLaw γ) (fun X => size X * tail 8 (partner v X)) (bulk γ) := by
  have hi : Expected volume (tail 8) polynomialMass := ⟨tail_int (by decide),le_rfl⟩
  have hm := hγ.spin_moment v (tail_continuous 8).measurable
    (fun w => (tail_pos _ _).le) (tail_one 8) hi
  refine (hm.scale zero_le_two).mono
    ((measurable_const.add measurable_fst.abs).mul
      ((tail_continuous 8).measurable.comp (continuous_partner continuous_const continuous_id).measurable))
    (fun X => mul_nonneg (size_pos _).le (tail_pos _ _).le) (fun X => ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    ((add_le_add (spinWeight_one X) (spinWeight_abs X)).trans_eq (two_mul _).symm) (tail_pos _ _).le

def radialBound (γ M C a B R δ s : ℝ) :=
  (2*B*M*s + 68*M^2*min s δ) * bulk γ +
    4*M*s*(partnerRate C a γ * (R^2*B + exp (-(a/2)*R^2)))

theorem Data.expected (hf : Data f M C a) (hγ : VerySoft γ) (hR : 1 ≤ R) (hs : FoldAngle s)
    (he : Steps ξ η p q p' q' δ) (hm : ∀ w, |gap ξ η p q p' q' f w| ≤ B) (v : Velocity) :
    Expected (spinLaw γ) (fun X => allowance M B δ s X (partner v X)
      (gap ξ η p q p' q' f (partner v X))) (radialBound γ M C a B R δ s) := by
  have h₀ := (abs_nonneg _).trans (hm 0)
  have h₁ := hf.ctrl.pos
  have h₂ := hs.1
  have h₃ := he.pos
  exact ((size_moment hγ v).scale (by positivity : 0 ≤ 2*B*M*s + 68*M^2*min s δ)).add
    ((spin_bound hγ hR (hf.gap_meas ξ η p q p' q') hm hf.nonneg hf.decay
      (hf.gaussian he) v).scale (by positivity : 0 ≤ 4*M*s))

set_option maxHeartbeats 500000 in
theorem Data.angle (hf : Data f M C a) (hγ : VerySoft γ) (hR : 1 ≤ R) (hs : FoldAngle s)
    (he : Steps ξ η p q p' q' δ) (hm : ∀ w, |gap ξ η p q p' q' f w| ≤ B)
    (hv : ∀ w, gap ξ η p q p' q' f w ≤ gap ξ η p q p' q' f v) :
    gap ξ η p q p' q' (fun w => (1/2:ℝ)*Decay.angularDrift γ f w s) v ≤
      radialBound γ M C a B R δ s := by
  have hi := hf.expected hγ hR hs he hm v
  have hq := (through_spin hf.background hγ hs).quotient ξ η p q p' q'
  have hb := (abs_nonneg _).trans (hm 0)
  have hk := (le_abs_self _).trans (hm v)
  have ht := hs.2.trans (show π/2 ≤ 2 by linarith [Real.pi_le_four])
  have hn : gainFactor γ (-s) = gainFactor γ s := by
    rw [gainFactor,neg_div,Real.cos_neg,gainFactor]
  have hpos (w : Velocity) := (hf.density.pos w).le
  have hh : gap ξ η p q p' q' (fun w => Decay.angularDrift γ f w s) v ≤
      radialBound γ M C a B R δ s + radialBound γ M C a B R δ s := by
    rw [hq.eq v]
    refine (integral_mono (hq.int v) (hi.add hi).integrable (fun X => ?_)).trans (hi.add hi).le
    rw [gap_add]
    rw [partner,sub_eq_add_neg]
    exact add_le_add
      ((move hγ hs X).pulse_bound ht (hs.gain_ge hγ) hf.ctrl hpos hf.second he hb hk hv _)
      ((move_neg hγ hs X).pulse_bound ht ((hs.gain_ge hγ).trans hn.ge) hf.ctrl
        hpos hf.second he hb hk hv _)
  rw [gap_scale ξ η p q p' q' _ (fun w => Decay.angularDrift γ f w s)]
  linarith only [hh]

end Appendix.ClassicalUpgrade
end FengWangKac.Boltzmann
