import FengWangKac.BoltzmannHSUcAngular

/-! # Maximum estimate for the difference of mixed collision quotients -/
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

def cost (b : Angular) (γ M C a : ℝ) :=
  1 + 2*M*moment b*bulk γ + 68*M^2*bulk γ +
    4*M*moment b*partnerRate C a γ

theorem cost_pos (hb : FirstMoment b) (hM : 0 ≤ M) (hC : 0 ≤ C) (ha : 0 < a) (γ : ℝ) :
    0 < cost b γ M C a := by
  have h₁ := hb.nonneg
  have h₂ := bulk_nonneg γ
  have h₃ := partnerRate_nonneg hC ha γ
  unfold cost
  positivity

def estimate (b : Angular) (γ M C a B R δ : ℝ) :=
  cost b γ M C a * (R^2*B + exp (-(a/2)*R^2) + modulus b δ)

theorem estimate_bound (hb : FirstMoment b) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (ha : 0 < a) (hB : 0 ≤ B) (hR : 1 ≤ R) (hδ : 0 ≤ δ) (γ : ℝ) :
    averaged b γ M C a B R δ ≤ estimate b γ M C a B R δ := by
  have h₁ := hb.nonneg
  have h₂ := bulk_nonneg γ
  have h₃ := partnerRate_nonneg hC ha γ
  have h₄ := hb.modulus_nonneg hδ
  have h₅ : B ≤ R^2*B := le_mul_of_one_le_left hB (one_le_pow₀ hR)
  let Z := R^2*B + exp (-(a/2)*R^2) + modulus b δ
  have hz : 0 ≤ Z := by unfold Z; positivity
  have hi : B ≤ Z := h₅.trans ((le_add_of_nonneg_right (exp_pos _).le).trans
    (le_add_of_nonneg_right h₄))
  have hj : modulus b δ ≤ Z := le_add_of_nonneg_left (by positivity)
  have hk : R^2*B + exp (-(a/2)*R^2) ≤ Z := le_add_of_nonneg_right h₄
  change _ ≤ cost b γ M C a * Z
  unfold cost averaged
  linarith only [hz,
    mul_le_mul_of_nonneg_left hi (show 0 ≤ 2*M*moment b*bulk γ by positivity),
    mul_le_mul_of_nonneg_left hj (show 0 ≤ 68*M^2*bulk γ by positivity),
    mul_le_mul_of_nonneg_left hk (show 0 ≤ 4*M*moment b*partnerRate C a γ by positivity)]

theorem Data.collision (hf : Data f M C a) (hγ : VerySoft γ) (hR : 1 ≤ R)
    (hb : FirstMoment b) (he : Steps ξ η p q p' q' δ)
    (hm : ∀ w, |gap ξ η p q p' q' f w| ≤ B)
    (hv : ∀ w, gap ξ η p q p' q' f w ≤ gap ξ η p q p' q' f v) :
    gap ξ η p q p' q' (Decay.collision (full b γ) f f) v ≤ estimate b γ M C a B R δ := by
  have hi := hb.average he.pos.le γ M C a B R
  have hq := (through_angle hf.second hγ hb.folded).quotient ξ η p q p' q'
  rw [hq.eq v]
  refine (integral_mono_ae (hq.int v) hi.integrable ?_).trans (hi.le.trans
    (estimate_bound hb hf.ctrl.pos.le hf.nonneg hf.decay ((abs_nonneg _).trans (hm v))
      hR he.pos.le γ))
  filter_upwards [angleMeasure_range hb.folded] with s hs
  exact hf.angle hγ hR hs he hm hv

end Appendix.ClassicalUpgrade
end FengWangKac.Boltzmann
