import FengWangKac.BoltzmannLogBudget

/-! # The finite-time logarithmic rate for very soft potentials -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : ℝ → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν : Measure Velocity} {ρ : ℝ} {I : Finset (Fin n)}
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m d₀ ρ₀ : ℝ} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}
variable {H : Velocity → ℝ} {x₁ y₁ : ℝ}
variable {α ν₀ β₀ μ₀ θ₀ a₀ b₀ : ℝ} {β : ℝ → ℝ}
variable {h : Velocity → ℝ} {p' : Pair}
open Sums
open Sharp.Rosenthal
variable {Z Y : Configuration n → ℝ} {B₀ : ℝ} {J : Pair → ℝ}
variable {ζ : Fin n → Fin n → Configuration n → ℝ}
variable {rate source : ℝ → ℝ}
variable {hf : PositiveDensity f} {g₁ : Velocity → ℝ} {g₂ : Pair → ℝ}
variable {B₁ B₂ B₃ κ₀ : ℝ} {r₀ r₁ r₂ r₃ : ℝ}
variable {N m₀ k₀ j₀ l₀ : ℕ} {U₁ : Configuration 1 → ℝ}
variable {Q : Configuration m₀ → ℝ}
variable {g₁' : Velocity → ℝ} {g₂' : Pair → ℝ}

private theorem log_cost_le (D E Y : ℝ) {z : ℝ} (hz : 1 ≤ z) :
    (3+D*z)*E+Y ≤ (1+|3*E+Y|+|D*E|)*z := by
  linarith only [hz,le_abs_self (3*E+Y),
    mul_le_mul_of_nonneg_left hz (abs_nonneg (3*E+Y)),
    mul_le_mul_of_nonneg_right (le_abs_self (D*E)) (zero_le_one.trans hz)]

/-- The first finite-time estimate of the very soft potential theorem.
The constant is uniform in the reference solution with the given bounds
and in the particle count. No comparison of the Gaussian exponents is required. -/
theorem very_soft_logarithmic (hc : 0 < c) (hC : 0 < C) (ha : 0 < a) (hA : 0 < A)
    (hl : 0 ≤ L) (hγ : VerySoft γ) (hb : PowerAngles b β ν₀ θ l D) (T : ℝ) :
    ∃ K > 0, ∀ {u : ℝ → Velocity → ℝ} (hu : LogSolution b γ u T c C a A L),
      ∀ {n : ℕ} (hn : 2 ≤ n),
      let X := hu.initial.datum.solution hn hb.folded hγ.nonpos
      WeakMaster b γ (u 0) C a (fun t => X t) ∧
      FiniteRate X u T (K*(1+log (n:ℝ))^4/n) := by
  obtain ⟨B,_,hp⟩ := log_budget hc hC ha hl hγ hb hA
  let E := exp (∫ _ in (0:ℝ)..T, B)
  let G := 256 * informationCost b γ L c C a A T * (1+4/a)^4
  let Y := tailError c C a A
  refine ⟨1+|3*E+Y|+|G*E|,by positivity,?_⟩
  intro u hu n hn
  have hi := (hu.source_bound hγ hb hn).le
  rw [← intervalIntegral.integral_of_le hu.time] at hi
  have hr := (hp hu hn).uniform hu hγ hb.folded hn hi
  refine ⟨hu.initial.datum.weak_master hn hb.folded hγ.1.le hγ.nonpos,hr.mono ?_⟩
  exact div_le_div_of_nonneg_right
    (log_cost_le G E Y (one_le_pow₀ (logFactor_one (show 1 ≤ n by omega))))
    (Nat.cast_nonneg _)

theorem LogSolution.logarithmic_rate (hu : LogSolution b γ u T c C a A L) (hγ : VerySoft γ)
    (hb : PowerAngles b β ν₀ θ l D) :
    ∃ K > 0, ∀ {n : ℕ} (hn : 2 ≤ n),
      let X := hu.initial.datum.solution hn hb.folded hγ.nonpos
      WeakMaster b γ (u 0) C a (fun t => X t) ∧
      FiniteRate X u T (K*(1+log (n:ℝ))^4/n) := by
  have h := hu.initial.bounds
  obtain ⟨K,hK,hp⟩ := very_soft_logarithmic h.lower_pos h.upper_pos h.decay h.exponent
    hu.initial.logControl.nonneg hγ hb T
  exact ⟨K,hK,hp hu⟩

end FengWangKac.Boltzmann
