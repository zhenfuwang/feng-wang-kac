import FengWangKac.BoltzmannTiltForwardPower
import FengWangKac.BoltzmannLogarithmicRate

/-! # The short-time cubic logarithmic rate for very soft potentials -/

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

open Matching.Tilt

theorem LogSolution.short_reference (hu : LogSolution b γ u T c C a A L) :
    ShortReference u T c A :=
  ⟨hu.time,hu.initial.bounds.lower_pos,hu.initial.bounds.exponent,
    fun t ht => (hu.slice t ht).density,
    fun t ht => ae_of_all _ (hu.slice t ht).bounds.lower⟩

/-- Section 14 with propagated logarithmic derivative bounds. The particle
solution starts from the full product, and no comparison between the two
Gaussian exponents is assumed. -/
theorem LogSolution.cubic_rate (hu : LogSolution b γ u T c C a A L) (hγ : VerySoft γ)
    (hb : PowerAngles b β ν₀ θ l D) :
    ∃ K > 0, ∀ {n : ℕ} (hn : 2 ≤ n),
      let X := hu.initial.datum.solution hn hb.folded hγ.nonpos
      WeakMaster b γ (u 0) C a (fun t => X t) ∧
      FiniteRate X u (min T ((n:ℝ)^((-5:ℝ)/6))) (K*(1+log (n:ℝ))^3/n) := by
  obtain ⟨K,hK,he⟩ := cubic_of_forward hb hγ hu.initial hu.short_reference
    (forward_control hb hγ hu)
  refine ⟨K,hK,fun {n} hn => ⟨hu.initial.datum.weak_master hn hb.folded hγ.1.le hγ.nonpos,?_⟩⟩
  rw [div_eq_mul_inv _ (n:ℝ),mul_assoc]
  exact he hn

/-- The same particle solution satisfies both time regimes. -/
theorem LogSolution.two_time_scales (hu : LogSolution b γ u T c C a A L) (hγ : VerySoft γ)
    (hb : PowerAngles b β ν₀ θ l D) :
    ∃ K > 0, ∀ {n : ℕ} (hn : 2 ≤ n),
      let X := hu.initial.datum.solution hn hb.folded hγ.nonpos
      WeakMaster b γ (u 0) C a (fun t => X t) ∧
      FiniteRate X u (min T ((n:ℝ)^((-5:ℝ)/6))) (K*(1+log (n:ℝ))^3/n) ∧
      FiniteRate X u T (K*(1+log (n:ℝ))^4/n) := by
  obtain ⟨K,hK,hs⟩ := hu.cubic_rate hγ hb
  obtain ⟨M,_,hl⟩ := hu.logarithmic_rate hγ hb
  refine ⟨max K M,hK.trans_le (le_max_left _ _),?_⟩
  intro n hn
  have hp := zero_le_one.trans (logFactor_one (show 1 ≤ n by omega))
  exact ⟨(hs hn).1,(hs hn).2.mono (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hp _)) (Nat.cast_nonneg _)),
    (hl hn).2.mono (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hp _)) (Nat.cast_nonneg _))⟩

end FengWangKac.Boltzmann
