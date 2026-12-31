import FengWangKac.BoltzmannVelocityWeightUniform

/-! # Fisher information with arbitrary even polynomial weights -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Fisher
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {ξ η z y p₁ p₂ q₁ q₂ : Velocity} {e d₀ e' : Direction} {r' Λ U J₀ B₀ K₀ D₀ : ℝ}
variable {x₀ x₁ x₂ : Event} {m₀ : ℕ} {h : Velocity → ℝ}
variable {P P' : Event → ℝ} {q₀ : Pair} {S₀ : Shell} {F₀ : Frame} {x₃ : Spin}
variable {G₀ G₁ G₂ : Velocity →L[ℝ] ℝ} {ι : Type*} [MeasurableSpace ι] {π₀ : Measure ι}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {φ φ₀ : Velocity → Velocity} {s₀ d₁ d₂ : ℝ} {i₀ : Fin 3}
variable {rates : ℕ → Rate} {χ : Direction → ℝ} {P₀ : Pair → ℝ}
namespace PowerWeight
open Approximation
variable {seq seq' : ℕ → Velocity → ℝ}
variable (j₀ : ℕ)

def degree : ℝ := (j₀:ℝ)+1
def weight (v : Velocity) := linearEnergy v ^ (j₀+1)
def info (f : Velocity → ℝ) :=
  4 * ∫ v, weight j₀ v * energyDensity (amplitude f) v

theorem degree_pos : 0 < degree j₀ := by unfold degree; positivity

theorem weight_pos (v : Velocity) : 0 < weight j₀ v := pow_pos (linearEnergy_pos v) _

theorem weight_continuous : Continuous (weight j₀) := by
  unfold weight linearEnergy
  fun_prop

theorem weight_bracket (v : Velocity) : weight j₀ v = bracket v^(2*(j₀+1)) := by
  rw [pow_mul,bracket_sq]
  rfl

theorem info_nonneg (f : Velocity → ℝ) : 0 ≤ info j₀ f :=
  mul_nonneg (by norm_num) (integral_nonneg fun v =>
    mul_nonneg (weight_pos j₀ v).le (sq_nonneg _))

theorem weight_derivative (v : Velocity) :
    HasFDerivAt (weight j₀)
      ((degree j₀ * linearEnergy v ^ j₀) • fderiv ℝ linearEnergy v) v := by
  simpa only [degree,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
    using ((Weighted.linear_derivative v).differentiableAt.hasFDerivAt.pow (j₀+1))

theorem weight_diff : Differentiable ℝ (weight j₀) :=
  fun v => (weight_derivative j₀ v).differentiableAt

theorem weight_derivative_continuous : Continuous (fderiv ℝ (weight j₀)) :=
  (show ContDiff ℝ 1 (weight j₀) from
    (contDiff_const.add (contDiff_norm_sq ℝ)).pow (j₀+1)).continuous_fderiv le_rfl

theorem weight_norm (v : Velocity) :
    ‖fderiv ℝ (weight j₀) v‖ ≤ (2*degree j₀) * weight j₀ v := by
  have hp := pow_pos (linearEnergy_pos v) j₀
  have hl : ‖v‖ ≤ linearEnergy v := by
    unfold linearEnergy
    nlinarith only [sq_nonneg (‖v‖-1/2)]
  have hk := mul_pos (degree_pos j₀) hp
  rw [(weight_derivative j₀ v).fderiv,norm_smul,Weighted.linear_norm,
    Real.norm_of_nonneg hk.le,weight,pow_succ]
  linarith only [mul_le_mul_of_nonneg_left hl hk.le]

def envelope (v : Velocity) := weight j₀ v * linearEnergy v

theorem envelope_eq (v : Velocity) : envelope j₀ v = bracket v^(2*(j₀+2)) := by
  rw [envelope,weight,← pow_succ,pow_mul,bracket_sq]
  rfl

theorem envelope_pos (v : Velocity) : 0 < envelope j₀ v :=
  mul_pos (weight_pos j₀ _) (linearEnergy_pos _)

theorem envelope_bell (ha : 0 < a) (C : ℝ) : Integrable (fun v => envelope j₀ v * bell C a v) := by
  simp_rw [envelope_eq]
  exact Continuation.power_bell (j₀+2) ha C

end PowerWeight
end Fisher
end FengWangKac.Boltzmann
