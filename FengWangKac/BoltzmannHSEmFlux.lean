import FengWangKac.BoltzmannHSEmDefs

/-! # A high power cutoff and its exact integration by parts on the sphere -/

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


namespace Two

def gradient (X : Velocity) (d : Direction) (δ : ℝ) (e : Direction) :=
  7 * bump d δ e ^ 12 * slope X d δ e

theorem gradient_cont (X : Velocity) (d : Direction) (δ : ℝ) :
    Continuous (gradient X d δ) :=
  (continuous_const.mul ((bump_cont d δ).pow 12)).mul (slope_cont X d δ)

theorem deriv (X : Velocity) (e d : Direction) (δ t : ℝ) :
    HasDerivAt (fun s => bump d δ (rotate (flow X s) e)^14)
      (gradient X d δ (rotate (flow X t) e)) t := by
  have h := (bump_deriv X e d δ t).pow 7
  simp only [← pow_mul,Nat.reduceMul,Nat.reduceSub,Nat.cast_ofNat] at h
  rw [show (fun s => bump d δ (rotate (flow X s) e)^14) =
      (fun s => bump d δ (rotate (flow X s) e)^2) ^ 7 by
    ext s
    rw [Pi.pow_apply,← pow_mul]]
  exact h

def flux (f : Velocity → ℝ) (S : Shell) (X : Velocity) (d : Direction) (δ : ℝ)
    (e : Direction) :=
  likelihood f S e * (bump d δ e ^ 14 * ⟪curl f S e, X⟫_ℝ +
    (2/(S.2:ℝ)) * gradient X d δ e)

theorem flux_cont (hf : LogSlice f c C a A L) (S : Shell)
    (X : Velocity) (d : Direction) (δ : ℝ) :
    Continuous (flux f S X d δ) :=
  (likelihood_cont hf S).mul (((bump_cont d δ).pow 14 |>.mul
    ((curl_cont hf S).inner (𝕜 := ℝ) continuous_const)).add
    (continuous_const.mul (gradient_cont X d δ)))

theorem flux_integral (hf : LogSlice f c C a A L) (S : Shell)
    (X : Velocity) (d : Direction) (δ : ℝ) :
    (∫ e, flux f S X d δ e ∂surface) = 0 := by
  refine rotational_zero (F := fun e => (2/(S.2:ℝ)) * (likelihood f S e * bump d δ e ^ 14)) X
    (continuous_const.mul ((likelihood_cont hf S).mul ((bump_cont d δ).pow 14)))
    (flux_cont hf S X d δ) ?_
  intro e t
  have hs : 0 < (S.2:ℝ) := S.2.property
  refine (((likelihood_deriv hf S X e t).mul (deriv X e d δ t)).const_mul
    (2/(S.2:ℝ))).congr_deriv ?_
  rw [flux]
  field_simp

theorem flux_zero (f : Velocity → ℝ) (S : Shell) (X : Velocity)
    (hd : 0 < δ) (he : e ∉ HSL.cap (d:Velocity) δ) :
    flux f S X d δ e = 0 := by
  simp [flux,gradient,bump_zero hd he]

theorem gradient_control (X : Velocity) (hd : 0 < δ) (hr : 0 < r)
    (he : e ∈ HSL.cap (d:Velocity) δ) :
    -(8 * bump d δ e ^ 7 * ‖X‖ * (7*bump d δ e ^ 6/(δ*r))) ≤ 2/r * gradient X d δ e := by
  have hh := mul_le_mul_of_nonneg_left (slope_control X hd hr he)
    (show 0 ≤ 7 * bump d δ e ^ 12 by positivity)
  unfold gradient
  convert hh using 1 <;> ring

end Two
end Fisher.LocalCap
end FengWangKac.Boltzmann
