import FengWangKac.BoltzmannAppendixJetCollision
import Mathlib.Analysis.Calculus.SmoothSeries

/-! # Taylor coefficients and a common convergence radius in the weighted space -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
namespace Regularized
open Higher HigherBernstein Bernstein Decay
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x₀ y₀ z ξ η : Velocity} {h h₀ g₀ f₀ : Velocity → ℝ}
variable {D' U U' V₀ B' σ₀ σ₁ α₀ L₀ L₁ L₂ R₀ t₀ T₀ : ℝ}
variable {k₀ m₀ j₀ : ℕ} {u₀ : ℝ → Velocity → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ} {rates : ℕ → Rate}
variable {stops : ℕ → ℝ} {φ : ℕ → ℕ}
variable {ρ : Measure ℝ} {Λ Λ₀ P₀ : ℝ} {P : Velocity → ℝ} {I : Word} {j₁ j₂ : Fin 3}

/-- Time Taylor coefficients already include the reciprocal factorial. -/
def coefficient (ρ : Measure ℝ) (γ a : ℝ) (h : Velocity → ℝ) : ℕ → Velocity → ℝ
  | 0 => h
  | n+1 => fun v => ((n:ℝ)+1)⁻¹ *
      ∑ ij ∈ (Finset.antidiagonal n).attach,
        rhs ρ γ a (coefficient ρ γ a h ij.val.1) (coefficient ρ γ a h ij.val.2) v
termination_by n => n
decreasing_by
  all_goals
    have he := Finset.mem_antidiagonal.mp ij.property
    omega

theorem coefficient_succ (ρ : Measure ℝ) (γ a : ℝ) (h : Velocity → ℝ) (n : ℕ) :
    coefficient ρ γ a h (n+1) = fun v => ((n:ℝ)+1)⁻¹ *
      ∑ ij ∈ Finset.antidiagonal n,
        rhs ρ γ a (coefficient ρ γ a h ij.1) (coefficient ρ γ a h ij.2) v := by
  funext v
  rw [coefficient]
  exact congrArg _ (Finset.sum_attach _ (fun ij : ℕ × ℕ =>
    rhs ρ γ a (coefficient ρ γ a h ij.1) (coefficient ρ γ a h ij.2) v))

theorem coefficient_recurrence (ρ : Measure ℝ) (γ a : ℝ) (h : Velocity → ℝ)
    (n : ℕ) (v : Velocity) :
    ((n:ℝ)+1) * coefficient ρ γ a h (n+1) v =
      ∑ ij ∈ Finset.antidiagonal n,
        rhs ρ γ a (coefficient ρ γ a h ij.1) (coefficient ρ γ a h ij.2) v := by
  rw [coefficient_succ, mul_inv_cancel_left₀ (by positivity)]

variable [IsFiniteMeasure ρ]

theorem coefficient_bound (hγ : VerySoft γ) (hp : MaxwellBounds a Λ)
    (hh : Guard 2 h K L R) (hl : 1 ≤ L) (n : ℕ) :
    Guard 2 (coefficient ρ γ a h n) (K * (price ρ γ a Λ * K)^n) L R := by
  have hk := hh.cap.nonneg
  have h₀ := zero_le_one.trans hl
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rwa [coefficient,pow_zero,mul_one]
    | succ n =>
      let Q := price ρ γ a Λ * K
      have ht (ij : ℕ × ℕ) (he : ij ∈ Finset.antidiagonal n) :
          Guard 2 (rhs ρ γ a (coefficient ρ γ a h ij.1) (coefficient ρ γ a h ij.2))
            (K * Q^(n+1)) L R := by
        have hs := Finset.mem_antidiagonal.mp he
        refine (guard_rhs (ρ := ρ) hγ hp (ih ij.1 (by omega)) (ih ij.2 (by omega)) hl).mono h₀ ?_
        rw [← hs,pow_succ,pow_add]
        unfold Q
        exact le_of_eq (by ring)
      have hx := (Guard.sum _ hh.cap.radius ht).scale ((n:ℝ)+1)⁻¹
      rw [Finset.sum_const,Finset.Nat.card_antidiagonal,nsmul_eq_mul,Nat.cast_add,
        Nat.cast_one,abs_of_pos (by positivity),inv_mul_cancel_left₀ (by positivity)] at hx
      rw [coefficient_succ]
      exact hx

end Regularized
end Appendix

end FengWangKac.Boltzmann
