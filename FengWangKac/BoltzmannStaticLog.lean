import FengWangKac.BoltzmannSharpTransferGlobal

/-! # Tail prices for one-site relative entropy -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Late
open Continuation Continuation.PairLimit
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {m : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n} {Z : ∀ n, ℝ → State n}
variable {seq : ℕ → Velocity → ℝ} {ι : Type*} {φ : ℕ → ℕ} {h : Velocity → ℝ}
variable {I J B' : ℝ}
variable {ρ : Velocity → ℝ} {q₁ : Velocity → ℝ} {q₂ H : Pair → ℝ}
variable {hf : PositiveDensity f} {hg : PositiveDensity g}
variable {E : Type*} [MeasurableSpace E] {π₀ : Measure E}
variable {D₀ : Jump π₀} {y : E → ℝ} {U : E × Direction → ℝ} {P : Event → ℝ}
open ParticleFI ParticleFI.Marginal
variable {a₀ j₀ k₀ n₀ : ℕ} {i₀ i₁ : Fin m}
variable {e : Fin j₀ ⊕ Fin m ≃ Fin n}
open Continuation.Viscosity Continuation.Viscosity.Comparison
namespace Static
variable {x₀ y₀ w₀ z₀ H₁ P₀ D₁ Q₁ S₀ m₀ : ℝ} {k₁ : ℕ} {ξ η : Velocity → ℝ}

def logCost (m : ℕ) : ℝ := (2*((m:ℝ)+1))^(m+1)

theorem logCost_pos (m : ℕ) : 0 < logCost m := by unfold logCost; positivity

theorem log_budget (hx : 0 < x₀) (hl : 0 ≤ log x₀) (m : ℕ) :
    log x₀ ^ (m+1) ≤ logCost m * √x₀ := by
  let a := 2*((m:ℝ)+1)
  have ha : 0 < a := by unfold a; positivity
  have hh : log x₀ ≤ a * exp (log x₀/a) := by
    rw [mul_comm,← div_le_iff₀ ha]
    linarith [Real.add_one_le_exp (log x₀/a)]
  refine (pow_le_pow_left₀ hl hh (m+1)).trans_eq ?_
  rw [mul_pow,← Real.exp_nat_mul,show ↑(m+1:ℕ) * (log x₀/a) = log x₀/2 by
    push_cast
    unfold a
    field_simp]
  rw [show exp (log x₀/2) = √x₀ by
    rw [← Real.sqrt_sq (exp_pos _).le,sq,← Real.exp_add,add_halves,Real.exp_log hx]]
  rfl

theorem log_truncate (hx : 0 < x₀) (hR : 0 < R) (m : ℕ) :
    log x₀ ≤ R + (logCost m / R^m) * √x₀ := by
  have hp := logCost_pos m
  rcases le_total (log x₀) R with hs|hs
  · exact hs.trans (le_add_of_nonneg_right (by positivity))
  refine le_add_of_nonneg_of_le hR.le ?_
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR.le hs m) (hR.le.trans hs)).trans ?_
  rw [mul_comm,← pow_succ]
  exact log_budget hx (hR.le.trans hs) m

end Static
end Late
end FengWangKac.Boltzmann
