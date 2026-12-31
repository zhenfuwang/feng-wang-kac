import FengWangKac.BoltzmannHSUcVolume
import FengWangKac.BoltzmannMorreyLoss

/-! # A quadratic loss estimate for the collision partner -/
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

open Decay Continuation.Morrey

theorem radial_majorant (hγ : VerySoft γ) (hR : 1 ≤ R)
    (hx : 0 ≤ s) (hm : s ≤ M) (z : Velocity) :
    ‖z‖^γ * ((1 + ‖z‖) * s) ≤
      (2*M/R) * localPower γ (R⁻¹ • z) + (2/R)*s := by
  have hr := zero_lt_one.trans_le hR
  have h₀ := hx.trans hm
  have hl := localPower_nonneg γ (R⁻¹ • z)
  rcases lt_or_ge ‖z‖ R with hz|hz
  · have h₁ : (1 + ‖z‖)*s ≤ 2*R*M :=
      mul_le_mul (by linarith) hm hx (by positivity)
    refine le_add_of_le_of_nonneg ((local_loss hr h₁ hz γ).trans
      (mul_le_mul_of_nonneg_right ?_ hl)) (by positivity)
    have hh := Real.rpow_le_rpow_of_exponent_le hR hγ.2
    rw [Real.rpow_neg hr.le,Real.rpow_two] at hh
    refine (mul_le_mul_of_nonneg_left hh (show 0 ≤ 2*R*M by positivity)).trans_eq ?_
    field_simp
  have ht := hr.trans_le hz
  have hh := Real.rpow_le_rpow_of_exponent_le (hR.trans hz) hγ.2
  rw [Real.rpow_neg ht.le,Real.rpow_two] at hh
  rw [← mul_assoc]
  refine le_add_of_nonneg_of_le (by positivity) (mul_le_mul_of_nonneg_right
    ((mul_le_mul hh (show 1 + ‖z‖ ≤ 2*‖z‖ by linarith) (by positivity) (by positivity)).trans ?_) hx)
  field_simp
  linarith

theorem spin_majorant (hγ : VerySoft γ) (hR : 1 ≤ R) (hf : Measurable f)
    (hm : ∀ w, |f w| ≤ M) (hi : Expected volume (fun w => |f w|) B) (v : Velocity) :
    Expected (spinLaw γ) (fun X => (1+|X.1|)*|f (partner v X)|)
      ((2*M/R)*(R^3 * Continuation.Morrey.price γ) + (2/R)*B) := by
  have hr := zero_lt_one.trans_le hR
  have hM := (abs_nonneg _).trans (hm 0)
  have hd : Expected volume (fun z => |f (v-z)|) B :=
    ⟨(integrable_comp_sub_left (fun w => |f w|) v).mpr hi.integrable,
      by rw [integral_sub_left_eq_self (fun w => |f w|) volume]; exact hi.le⟩
  have hs : Expected (powerLaw γ) (fun z => (1+‖z‖)*|f (v-z)|)
      ((2*M/R)*(R^3*Continuation.Morrey.price γ) + (2/R)*B) := by
    rw [powerLaw_expected]
    refine (((scaled_price hγ hr).scale (by positivity : 0 ≤ 2*M/R)).add
      (hd.scale (by positivity : 0 ≤ 2/R))).mono (by fun_prop) (fun _ => by positivity)
        (fun z => radial_majorant hγ hR (abs_nonneg _) (hm (v-z)) z)
  simpa only [spoke_norm,partner] using spinLaw_expected γ 0 (by fun_prop) hs

def partnerRate (C a γ : ℝ) :=
  2*Continuation.Morrey.price γ + 32*polynomialMass + 2*volumeCost C a*polynomialMass

theorem partnerRate_nonneg (hC : 0 ≤ C) (ha : 0 < a) (γ : ℝ) :
    0 ≤ partnerRate C a γ := by
  have hv : 0 ≤ volumeCost C a := mul_nonneg hC (polynomialPrice_pos (half_pos ha) 8).le
  have hp := price_nonneg γ
  have hm := polynomialMass_nonneg
  unfold partnerRate
  positivity

theorem spin_bound (hγ : VerySoft γ) (hR : 1 ≤ R) (hf : Measurable f)
    (hm : ∀ w, |f w| ≤ M) (hC : 0 ≤ C) (ha : 0 < a) (hG : ∀ w, |f w| ≤ bell C a w)
    (v : Velocity) :
    Expected (spinLaw γ) (fun X => (1+|X.1|)*|f (partner v X)|)
      (partnerRate C a γ * (R^2*M + exp (-(a/2)*R^2))) := by
  have hr := zero_lt_one.trans_le hR
  have hM := (abs_nonneg _).trans (hm 0)
  refine (spin_majorant hγ hR hf hm (volume_control hf hC ha hm hG hr) v).trans ?_
  have hv : 0 ≤ volumeCost C a := mul_nonneg hC (polynomialPrice_pos (half_pos ha) 8).le
  have hp := price_nonneg γ
  have ht := polynomialMass_nonneg
  set E := exp (-(a/2)*R^2)
  have he : 0 < E := Real.exp_pos _
  have hx : 0 ≤ 2*volumeCost C a*E*polynomialMass := by positivity
  unfold partnerRate
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hR hx,
    show 0 ≤ 2*Continuation.Morrey.price γ*E*R by positivity,show 0 ≤ 32*polynomialMass*E*R by positivity,
    show 0 ≤ 2*volumeCost C a*polynomialMass*R^3*M by positivity]

end Appendix.ClassicalUpgrade
end FengWangKac.Boltzmann
