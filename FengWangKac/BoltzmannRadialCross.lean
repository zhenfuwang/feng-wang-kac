import FengWangKac.BoltzmannRadialCycle

/-! # First crossing of an intermediate level along a discrete arc -/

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
namespace Radial

open Approximation
variable {seq : ℕ → Velocity → ℝ}
variable {κ θ₁ ℓ α₀ α₁ ζ ζ₀ : ℝ} {σ₁ : ℕ → ℕ}
variable {p₁' p₂' z z' Y M N a₀ b₀ c₀ P₁ P₂ H₁ H₂ u₁ u₂ w₁ w₂ σ₀ ρ₁ δ₁ δ₂ B₁ B₂ A₀ : ℝ}

theorem large_jump (ha : 0 < a) (hd : 0 < d)
    (he : 0 < ε) (hu : ε ≤ 1/4) (h₁ : a-ε*a ≤ c) (h₂ : d ≤ a-2*ε*a) :
    a/2*(toll ε)^2 ≤ (√c-√d)^2 := by
  have hf : 0 ≤ a-ε*a := by nlinarith
  have hw : √(a-ε*a) ≤ √a := Real.sqrt_le_sqrt (by nlinarith)
  have hx : √d ≤ √a := Real.sqrt_le_sqrt (by nlinarith)
  have hv : ε/2*√a ≤ √(a-ε*a)-√d := by
    apply le_of_mul_le_mul_left _ (show 0 < √(a-ε*a)+√d by positivity)
    have hh := mul_le_mul_of_nonneg_right (add_le_add hw hx) (show 0 ≤ ε/2*√a by positivity)
    linarith only [hh,h₂,Real.sq_sqrt hf,Real.sq_sqrt hd.le,
      congrArg (fun z => ε*z) (Real.sq_sqrt ha.le)]
  have hp := (mul_le_mul_of_nonneg_right (toll_le he hu) (Real.sqrt_nonneg a)).trans
    (hv.trans (sub_le_sub (Real.sqrt_le_sqrt h₁) le_rfl))
  have hq := pow_le_pow_left₀ (mul_nonneg (toll_pos he).le (Real.sqrt_nonneg _)) hp 2
  rw [mul_pow,Real.sq_sqrt ha.le] at hq
  nlinarith only [hq,mul_nonneg ha.le (sq_nonneg (toll ε))]

theorem cross_step {F : ℕ → ℝ} (h₀ : a ≤ F 0) (h : F n < a) :
    ∃ i < n, a ≤ F i ∧ F (i+1) < a := by
  induction n with
  | zero => exact False.elim (h.not_ge h₀)
  | succ n ih =>
    rcases lt_or_ge (F n) a with hh|hh
    · obtain ⟨i,hi,hi'⟩ := ih hh
      exact ⟨i,Nat.lt_succ_of_lt hi,hi'⟩
    exact ⟨n,Nat.lt_succ_self _,hh,h⟩

end Radial
end Fisher
end FengWangKac.Boltzmann
