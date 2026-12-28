import FengWangKac.BoltzmannRelaxationDrift

/-! # The positive exponent margin above the Coulomb endpoint -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Relaxation
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix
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
variable {x₀ y₀ x₁ y₁ x₂ y₂ X₀ Y₀ G₁ K₂ a₀ b₀ d₀' δ₀ : ℝ} {i₁ j₁ : ℕ}
variable {seq : ℕ → Velocity → ℝ} {times : ℕ → ℝ}

structure Threshold (γ A R : ℝ) : Prop where
  one : 1 ≤ R
  coeff : A ≤ R
  growth : 32*A ≤ R ^ (γ+3)

theorem threshold (hγ : VerySoft γ) (A : ℝ) : ∃ R, Threshold γ A R := by
  have ht := tendsto_rpow_atTop (by linarith only [hγ.1] : 0 < γ+3)
  obtain ⟨R,h₁,h₂,h₃⟩ := ((eventually_ge_atTop (1:ℝ)).and
    ((eventually_ge_atTop A).and (ht.eventually (eventually_ge_atTop (32*A))))).exists
  exact ⟨R,h₁,h₂,h₃⟩

theorem Threshold.dominates (ht : Threshold γ A R) (hγ : VerySoft γ)
    (hx : R ≤ X₀) (hr : 0 < r) (hs : r ≤ 2*X₀) :
    2*A*X₀^3 ≤ r^γ * (X₀^6/2) := by
  have hR := zero_lt_one.trans_le ht.one
  have hp := hR.trans_le hx
  have he := ht.growth.trans (Real.rpow_le_rpow hR.le hx
    (by linarith only [hγ.1] : 0 ≤ γ+3))
  rw [Real.rpow_add hp,show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast] at he
  have hw := Real.rpow_le_rpow_of_nonpos hr hs hγ.nonpos
  rw [Real.mul_rpow zero_le_two hp.le] at hw
  have h₂ : 1/8 ≤ (2:ℝ) ^ γ := by
    refine le_trans (b := (2:ℝ)^(-(3:ℝ))) ?_
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hγ.1.le)
    rw [Real.rpow_neg zero_le_two,show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    norm_num
  have h₃ := (mul_le_mul_of_nonneg_right h₂ (Real.rpow_nonneg hp.le γ)).trans hw
  linarith only [mul_le_mul_of_nonneg_right he (pow_pos hp 3).le,
    mul_le_mul_of_nonneg_right h₃ (pow_pos hp 6).le]

theorem cancel_speed (γ : ℝ) (hr : 0 ≤ r) :
    r ^ γ * r^2 ≤ r ^ (γ+2) := by
  rcases hr.eq_or_lt with he | hp
  · subst r
    rw [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero]
    exact Real.rpow_nonneg le_rfl _
  rw [Real.rpow_add hp,Real.rpow_two]

end Relaxation

end FengWangKac.Boltzmann
