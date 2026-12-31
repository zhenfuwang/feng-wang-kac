import FengWangKac.BoltzmannHSLzDensity

/-! # Localized integration by parts for the collision sphere -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Fisher.LocalCap
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport

variable {v₀ v w x y z X Y Z U D' : Velocity} {e d : Direction} {f g : Velocity → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ η γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ}
variable {q p : Pair} {b : Angular} {W : Pair → ℝ} {S : Shell}


def transport (f : Velocity → ℝ) (S : Shell) (X : Velocity) (d : Direction) (δ : ℝ)
    (e : Direction) :=
  likelihood f S e * (bump d δ e ^ 2 * ⟪curl f S e, X⟫_ℝ +
    (2/(S.2:ℝ)) * slope X d δ e)

theorem transport_cont (hf : LogSlice f c C a A L) (S : Shell)
    (X : Velocity) (d : Direction) (δ : ℝ) :
    Continuous (transport f S X d δ) :=
  (likelihood_cont hf S).mul (((bump_cont d δ).pow 2 |>.mul
    ((curl_cont hf S).inner (𝕜 := ℝ) continuous_const)).add
    (continuous_const.mul (slope_cont X d δ)))

theorem transport_integral (hf : LogSlice f c C a A L) (S : Shell)
    (X : Velocity) (d : Direction) (δ : ℝ) :
    (∫ e, transport f S X d δ e ∂surface) = 0 := by
  refine rotational_zero (F := fun e => (2/(S.2:ℝ)) * (likelihood f S e * bump d δ e ^ 2)) X
    (continuous_const.mul ((likelihood_cont hf S).mul ((bump_cont d δ).pow 2)))
    (transport_cont hf S X d δ) ?_
  intro e t
  have hs : 0 < (S.2:ℝ) := S.2.property
  refine (((likelihood_deriv hf S X e t).mul (bump_deriv X e d δ t)).const_mul
    (2/(S.2:ℝ))).congr_deriv ?_
  rw [transport]
  field_simp

theorem transport_zero (f : Velocity → ℝ) (S : Shell) (X : Velocity)
    (hd : 0 < δ) (he : e ∉ HSL.cap (d:Velocity) δ) :
    transport f S X d δ e = 0 := by
  simp [transport,slope,bump_zero hd he]

theorem slope_control (X : Velocity) (hd : 0 < δ) (hr : 0 < r)
    (he : e ∈ HSL.cap (d:Velocity) δ) :
    -(8 * bump d δ e * ‖X‖ * (1/(δ*r))) ≤ 2/r * slope X d δ e := by
  refine neg_le.mp ((neg_le_abs (2/r * slope X d δ e)).trans ?_)
  rw [abs_mul,abs_of_pos (by positivity : 0 < 2/r)]
  refine (mul_le_mul_of_nonneg_left (slope_le X hd he) (by positivity)).trans_eq ?_
  field_simp
  ring

end Fisher.LocalCap
end FengWangKac.Boltzmann
