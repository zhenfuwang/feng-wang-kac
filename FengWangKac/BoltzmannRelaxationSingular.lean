import FengWangKac.BoltzmannRelaxationPair
import FengWangKac.BoltzmannSpinMoment

/-! # Local integrability of the squared residual singularity against a cubic density -/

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

def radialCost (γ B : ℝ) := (∫ z, localPower γ z) + 1 + B

theorem singular (hγ : VerySoft γ) (z : Velocity) (hx : 0 ≤ x₀) :
    (‖z‖^(γ+2))^2 * x₀ ≤ localPower γ z + x₀ + x₀^3 := by
  have hz := norm_nonneg z
  have hp := localPower_nonneg γ z
  have hs : 0 ≤ ‖z‖^(γ+2) := Real.rpow_nonneg hz _
  have h₁ : ‖z‖^(γ+2) ≤ 1 → (‖z‖^(γ+2))^2 * x₀ ≤ localPower γ z + x₀ + x₀^3 := by
    intro h
    have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs h 2) hx
    linarith only [hh,hp,pow_nonneg hx 3]
  rcases hz.eq_or_lt with he | he
  · apply h₁
    rw [← he]
    by_cases h : γ+2 = 0
    · simp [h]
    rw [Real.zero_rpow h]
    exact zero_le_one
  rcases lt_or_ge ‖z‖ 1 with hl | hl
  · rcases le_total x₀ (‖z‖^(γ+2)) with h | h
    · have hu : (‖z‖^(γ+2))^3 ≤ localPower γ z := by
        rw [localPower,indicator_of_mem (show ‖z‖ ∈ Iio (1:ℝ) from hl),← Real.rpow_natCast,
          ← Real.rpow_mul hz]
        apply Real.rpow_le_rpow_of_exponent_ge he hl.le
        push_cast
        linarith only [hγ.1]
      linarith only [hu,hx,pow_nonneg hx 3,mul_le_mul_of_nonneg_left h (sq_nonneg (‖z‖^(γ+2)))]
    linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs h 2) hx,hx,hp]
  exact h₁ (Real.rpow_le_one_of_one_le_of_nonpos hl (by linarith only [hγ.2]))

theorem singular_mean (hf : PositiveDensity f) (hm : Measurable f) (hγ : VerySoft γ)
    (hB : Expected volume (fun w => f w^3) B) (v : Velocity) :
    Expected volume (fun w => (speed (v,w) ^ (γ+2))^2 * f w) (radialCost γ B) := by
  have hi : Expected volume (fun w => localPower γ (v-w)) (∫ z, localPower γ z) :=
    ⟨(integrable_comp_sub_left _ v).mpr hγ.localPower_integrable,
      by rw [integral_sub_left_eq_self]⟩
  have hj : Expected volume f 1 := ⟨hf.integrable,hf.mass.le⟩
  refine ((hi.add hj).add hB).mono ?_ (fun w => mul_nonneg (sq_nonneg _) (hf.pos _).le)
    (fun w => singular hγ (v-w) (hf.pos _).le)
  exact (((continuous_speed.measurable.comp measurable_prodMk_left).pow_const
    (γ+2)).pow_const (2:ℕ)).mul hm

end Relaxation

end FengWangKac.Boltzmann
