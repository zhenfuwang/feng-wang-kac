import FengWangKac.BoltzmannScorePowerDisintegrate
import FengWangKac.BoltzmannScorePowerCompare

/-! # Extract one particle from the two weighted Fisher channels -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace ScorePower
open Appendix.ClassicalUpgrade hiding sample
open Fisher Fisher.LocalCap Appendix.Regularized Appendix.Regularized.Transport
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x y z ξ ζ h : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i j k : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {X Y H N Z G E Q p q θ c₀ A₀ R₀ L₀ : ℝ}
variable {J J' : Spin} {V W : Frame} {e e' σ : Direction}
variable {F : Spin → ℝ} {ψ : ℝ → ℝ} {P₀ : ℝ → Spin → ℝ}
open LocalMass.Interior.Bootstrap.Flow

open PowerWeight.Retained

theorem norm_pair (v w : Velocity) : ‖v+w‖^2 ≤ 2*‖v‖^2 + 2*‖w‖^2 := by
  linarith only [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le v w) 2,
    sq_nonneg (‖v‖ - ‖w‖)]

theorem split_pair (f : Velocity → ℝ) (p q : Pair) :
    ‖PowerWeight.Retained.increment f p q‖^2 ≤ 2 * ‖Fisher.parallel f p - Fisher.parallel f q‖^2 +
       4 * (magnitude f p.2 ^ 2 + magnitude f q.2 ^ 2) := by
  have he : PowerWeight.Retained.increment f p q = (Fisher.parallel f p - Fisher.parallel f q) +
      (logGradient f q.2 + -logGradient f p.2) := by unfold Fisher.parallel PowerWeight.Retained.increment; abel
  rw [he,magnitude,magnitude]
  have hh := norm_pair (logGradient f q.2) (-logGradient f p.2)
  rw [norm_neg] at hh
  linarith only [norm_pair (Fisher.parallel f p - Fisher.parallel f q)
    (logGradient f q.2 + -logGradient f p.2),hh]

theorem single (j : ℕ) (f : Velocity → ℝ) (p q : Pair) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (h : X ≤ Y * PowerWeight.weight j q.1) :
    X * ‖PowerWeight.Retained.increment f p q‖^2 ≤ 4 * Y * PowerWeight.Retained.gain j f p q +
       4 * X * (magnitude f p.2 ^ 2 + magnitude f q.2 ^ 2) := by
  let H := magnitude f p.2 ^ 2 + magnitude f q.2 ^ 2
  by_cases hs : ‖PowerWeight.Retained.increment f p q‖^2 ≤ 4 * H
  · change _ ≤ _ + 4 * X * H
    linarith only [mul_le_mul_of_nonneg_left hs hX,mul_nonneg hY (gain_nonneg j f p q)]
  have ha : PowerWeight.weight j q.1 * (‖PowerWeight.Retained.increment f p q‖^2 - 4 * H) ≤
      4 * PowerWeight.Retained.gain j f p q := by
    have hh : 0 ≤ H := add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hb := mul_nonneg (surplus_bounds j q).1 hh
    unfold PowerWeight.Retained.gain
    unfold surplus at hb ⊢
    unfold H at hb ⊢
    linarith only [hb,mul_le_mul_of_nonneg_left (split_pair f p q) (PowerWeight.floor_nonneg j q)]
  change _ ≤ _ + 4 * X * H
  linarith only [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr (not_le.mp hs).le),
    mul_le_mul_of_nonneg_left ha hY]

def enlarge (k : ℕ) := (5:ℝ)^3 * 2^(k+5)

theorem enlarge_pos (k : ℕ) : 0 < enlarge k := by unfold enlarge; positivity

theorem compare_weight (hγ : VerySoft γ) (hJ : ‖partner x J‖ ≤ 4)
    (hj : 0 < J.1) (hk : ‖h‖ ≤ 1) (k : ℕ) :
    bracket x^(k+2) ≤ enlarge k * |J.1|^γ * PowerWeight.weight (k+5) (x+h) := by
  have hx := bracket_pos x
  have h₁ : 1 ≤ 5 * bracket x := by linarith only [bracket_ge_one x]
  have ht : (5 * bracket x)^(-(3:ℝ)) ≤ |J.1|^γ :=
    (Real.rpow_le_rpow_of_exponent_le h₁ hγ.1.le).trans
      (Real.rpow_le_rpow_of_nonpos (abs_pos.mpr hj.ne') (speed hJ) (by linarith [hγ.2]))
  rw [Real.rpow_neg (by positivity),Real.rpow_ofNat,inv_le_iff_one_le_mul₀ (by positivity)] at ht
  have hw : bracket x^(k+5) ≤ 2^(k+5)*PowerWeight.weight (k+5) (x+h) := by
    rw [PowerWeight.weight_bracket]
    refine (pow_le_pow_left₀ hx.le (bracket_local hk x) (k+5)).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (bracket_ge_one _) (by omega))
      (by positivity)
  refine (le_mul_of_one_le_right (pow_nonneg hx.le (k+2)) ht).trans ?_
  rw [mul_pow,show bracket x^(k+2) * (|J.1|^γ * (5^3 * bracket x^3)) =
    (5^3*|J.1|^γ)*bracket x^(k+5) by rw [show k+5 = k+2+3 by omega,pow_add _ (k+2)]; ring]
  refine (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 5^3 * |J.1|^γ)).trans ?_
  unfold enlarge
  exact le_of_eq (by ring)

end ScorePower
end FengWangKac.Boltzmann.Continuation.Viscosity
