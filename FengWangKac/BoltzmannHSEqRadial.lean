import FengWangKac.BoltzmannHSEqWeights
import FengWangKac.BoltzmannHSLmBounds

/-! # Radial costs at an arbitrary interpolation length -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Partial
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P Q N G Z V σ d₀ p q τ₀ η₀ : ℝ}
open Fisher.LocalCap

open Appendix.Regularized Decay
variable {c₀ A₀ Λ : ℝ}
open Viscosity Appendix.ClassicalUpgrade
open Appendix.ClassicalUpgrade.HigherOrder
namespace Smoothing

variable {ν₁ μ α₀ Λ₀ W H : ℝ} {β₁ : ℝ → ℝ}
variable {ξ ξ' y₀ y₁ y₂ : Velocity} {J : Spin}
theorem outer_power (hγ : VerySoft γ) (he : γ₀ ≤ γ)
    (hr : r ∈ Ioc (0:ℝ) 1) (hz : r ≤ ‖z‖) :
    ‖z‖^γ * (1+‖z‖^2) ≤ 2*r^γ₀ := by
  have hp := hr.1.trans_le hz
  have hy := Real.rpow_le_rpow_of_nonpos hr.1 hz (show γ ≤ 0 by linarith [hγ.2])
  have hx := Real.rpow_le_rpow_of_exponent_ge hr.1 hr.2 he
  rw [mul_add,mul_one,← Real.rpow_two,← Real.rpow_add hp]
  have hu := Real.rpow_le_rpow_of_nonpos hr.1 hz (show γ+2 ≤ 0 by linarith [hγ.2])
  have hv := Real.rpow_le_rpow_of_exponent_ge hr.1 hr.2
    (show γ₀ ≤ γ+2 by linarith)
  linarith

theorem inner_power (hγ : VerySoft γ) (hγ₀ : VerySoft γ₀) (he : γ₀ ≤ γ)
    (hr : r ∈ Ioc (0:ℝ) 1) (hz : ‖z‖ < r) (hx : 0 ≤ x) (hb : x ≤ M) :
    ‖z‖^γ * ((1+‖z‖^2)*x) ≤ 2*M*r^γ₀ * localPower γ₀ (r⁻¹ • z) := by
  have ht : ‖z‖^γ ≤ ‖z‖^γ₀ := by
    rcases (norm_nonneg z).eq_or_lt with h|h
    · rw [← h,Real.zero_rpow (by linarith [hγ.2] : γ ≠ 0),
        Real.zero_rpow (by linarith [hγ₀.2] : γ₀ ≠ 0)]
    exact Real.rpow_le_rpow_of_exponent_ge h (hz.le.trans hr.2) he
  have hl := pow_le_pow_left₀ (norm_nonneg z) (hz.le.trans hr.2) 2
  refine (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ (1+‖z‖^2)*x)).trans ?_
  exact Morrey.local_loss hr.1 (mul_le_mul (by linarith : 1+‖z‖^2 ≤ 2) hb hx zero_le_two)
    hz γ₀

theorem spin_estimate (hγ : VerySoft γ) (hγ₀ : VerySoft γ₀) (he : γ₀ ≤ γ)
    (hr : r ∈ Ioc (0:ℝ) 1) (hf : Measurable f) (hn : ∀ w, 0 ≤ f w)
    (hM : ∀ w, f w ≤ M) (hi : Expected volume f (K*r^3)) (v : Velocity) :
    Expected (spinLaw γ) (fun X => spinWeight X * f (partner v X))
      ((2*M*Morrey.price γ₀ + 2*K)*r^(3+γ₀)) := by
  have h₀ := hr.1
  have hp := (hn 0).trans (hM 0)
  have h₁ : Expected volume (fun z => f (v-z)) (K*r^3) :=
    ⟨(integrable_comp_sub_left _ v).mpr hi.integrable,by rw [integral_sub_left_eq_self]; exact hi.le⟩
  have h₂ := (Morrey.scaled_price hγ₀ h₀).scale (by positivity : 0 ≤ 2*M*r^γ₀)
  have h₃ := h₁.scale (by positivity : 0 ≤ 2*r^γ₀)
  have h₄ : Expected (powerLaw γ) (fun z => (1+‖z‖^2)*f (v-z))
      ((2*M*Morrey.price γ₀ + 2*K)*r^(3+γ₀)) := by
    rw [powerLaw_expected]
    refine ((h₂.add h₃).mono (by fun_prop) (fun z => by have := hn (v-z); positivity)
      (fun z => ?_)).trans (le_of_eq ?_)
    · rcases lt_or_ge ‖z‖ r with h|h
      · exact le_add_of_le_of_nonneg (inner_power hγ hγ₀ he hr h (hn _) (hM _))
          (mul_nonneg (by positivity) (hn _))
      rw [← mul_assoc]
      exact le_add_of_nonneg_of_le (mul_nonneg (by positivity) (localPower_nonneg _ _))
        (mul_le_mul_of_nonneg_right (outer_power hγ he hr h) (hn _))
    rw [Real.rpow_add h₀,Real.rpow_ofNat]
    ring
  simpa only [spoke_norm,sq_abs,spinWeight,partner] using
    spinLaw_expected γ 0 (by fun_prop) h₄

def spinBudget (γ M K : ℝ) := 2*M*Morrey.price γ + 2*K

theorem spinBudget_nonneg (hM : 0 ≤ M) (hK : 0 ≤ K) (γ : ℝ) :
    0 ≤ spinBudget γ M K :=
  add_nonneg (mul_nonneg (by positivity) (Morrey.price_nonneg _)) (by positivity)

theorem spin_base (hγ : VerySoft γ) (hγ₀ : VerySoft γ₀) (he : γ₀ ≤ γ)
    (hf : Measurable f) (hn : ∀ w, 0 ≤ f w)
    (hM : ∀ w, f w ≤ M) (hi : Expected volume f K) (v : Velocity) :
    Expected (spinLaw γ) (fun X => spinWeight X * f (partner v X)) (spinBudget γ₀ M K) := by
  simpa only [Real.one_rpow,mul_one,spinBudget] using
    spin_estimate hγ hγ₀ he (show (1:ℝ) ∈ Ioc 0 1 from ⟨zero_lt_one,le_rfl⟩) hf hn hM
      (K := K) (by simpa using hi) v


end Smoothing

end FengWangKac.Boltzmann.Continuation.Partial
