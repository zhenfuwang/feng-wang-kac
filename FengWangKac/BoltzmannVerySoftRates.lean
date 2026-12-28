import FengWangKac.BoltzmannCubicRate
import FengWangKac.BoltzmannVerySoftInverse

/-! # All three very soft entropy rates for the same particle law -/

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
variable {g : Velocity → ℝ} {v w ξ η : Velocity}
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
variable {Φ Ψ : Configuration n → ℝ} {U₀ D₀ M₀ R₀ K₁ K₂ : ℝ}
variable {χ ψ₀ : Pair → ℝ} {e₀ : ℝ} {ζ₀ : Direction → ℝ}

/-- A common constant for the two windows and the strict exponent refinement.
Each finite rate also includes the entropy and L¹ estimates for every marginal. -/
def VerySoftRates (b : Angular) (γ : ℝ) (u : ℝ → Velocity → ℝ) (T C a A : ℝ) : Prop :=
  ∃ K > 0, ∀ n : ℕ, 2 ≤ n → ∃ X : ℝ → State n,
    WeakMaster b γ (u 0) C a (fun t => X t) ∧
    FiniteRate X u T (K * (1 + log (n:ℝ))^4 / n) ∧
    FiniteRate X u (min T ((n:ℝ)^((-5:ℝ)/6))) (K * (1 + log (n:ℝ))^3 / n) ∧
    (A < 2*a → FiniteRate X u T (K/n))

theorem LogSolution.all_rates (hu : LogSolution b γ u T c C a A L) (hγ : VerySoft γ)
    (hb : PowerAngles b β ν₀ θ l D) : VerySoftRates b γ u T C a A := by
  obtain ⟨K,hK,hr⟩ := hu.two_time_scales hγ hb
  have hi : ∃ M ≥ 0, ∀ (n : ℕ) (hn : 2 ≤ n), A < 2*a →
      FiniteRate (hu.initial.datum.solution hn hb.folded hγ.nonpos) u T (M/n) := by
    by_cases ha : A < 2*a
    · have hf := hu.initial
      obtain ⟨M,hM,hm⟩ := very_soft_inverse hf.bounds.lower_pos hf.bounds.upper_pos
        hf.bounds.decay hf.logControl.nonneg hγ hb ha T
      exact ⟨M,hM.le,fun _ hn _ => (hm hu hn).2⟩
    exact ⟨0,le_rfl,fun _ _ h => (ha h).elim⟩
  obtain ⟨M,_,hm⟩ := hi
  refine ⟨max K M,hK.trans_le (le_max_left _ _),fun n hn => ?_⟩
  obtain ⟨hw,hs,hl⟩ := hr hn
  have hp := zero_le_one.trans (logFactor_one (show 1 ≤ n by omega))
  refine ⟨_,hw,hl.mono ?_,hs.mono ?_,fun ha => (hm n hn ha).mono ?_⟩
  · exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hp _)) (Nat.cast_nonneg _)
  · exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hp _)) (Nat.cast_nonneg _)
  exact div_le_div_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)

end FengWangKac.Boltzmann
