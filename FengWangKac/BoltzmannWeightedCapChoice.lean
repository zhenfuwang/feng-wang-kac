import FengWangKac.BoltzmannWeightedDissGrazing
import FengWangKac.BoltzmannHSEaaShell

/-! # Choose the reference gradient at the cap center using the shell weights -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Fisher.LocalCap
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport

variable {v₀ v w x y z X Y Z U D' : Velocity} {e d : Direction} {f g : Velocity → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ η γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ}
variable {q p : Pair} {b : Angular} {W : Pair → ℝ} {S : Shell}


namespace Nested.Endpoint
variable {H J G P Q V W' I k ι : ℝ}

variable {n i j : ℕ} {θ α : ℝ}
namespace Polynomial
open PowerWeight.Retained
variable (j₀ : ℕ)

/-- The choice depends on the cap center alone. It is fixed while the
integration by parts is carried out over the incoming direction. -/
def reference (f : Velocity → ℝ) (q : Pair) :=
  if PowerWeight.weight j₀ q.1 ≤ 2*PowerWeight.floorWeight j₀ q
  then parallel f q else logGradient f q.1

theorem near_increment (f : Velocity → ℝ) (p q : Pair) :
    ‖parallel f p - logGradient f q.1‖^2 ≤ 2*‖PowerWeight.Retained.increment f p q‖^2 + 2*‖logGradient f p.2‖^2 := by
  have he : parallel f p - logGradient f q.1 = PowerWeight.Retained.increment f p q + logGradient f p.2 := by
    rw [parallel,PowerWeight.Retained.increment]
    abel
  rw [he]
  linarith only [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (PowerWeight.Retained.increment f p q)
    (logGradient f p.2)) 2,sq_nonneg (‖PowerWeight.Retained.increment f p q‖-‖logGradient f p.2‖)]

theorem reference_bound (f : Velocity → ℝ) (p q : Pair) (hρ : 0 ≤ ρ)
    (hq : 1 ≤ ρ*PowerWeight.weight j₀ q.1) :
    ‖parallel f p - reference j₀ f q‖^2 ≤
      16 * (ρ*PowerWeight.Retained.gain j₀ f p q) + 2*‖logGradient f p.2‖^2 := by
  have h₁ := mul_nonneg hρ (mul_nonneg (PowerWeight.floor_nonneg j₀ q)
    (sq_nonneg ‖parallel f p - parallel f q‖))
  have h₂ := mul_nonneg hρ (mul_nonneg (surplus_bounds j₀ q).1 (sq_nonneg ‖PowerWeight.Retained.increment f p q‖))
  rw [reference,PowerWeight.Retained.gain]
  split_ifs with h
  · have hi := hq.trans (mul_le_mul_of_nonneg_left h hρ)
    linarith only [mul_le_mul_of_nonneg_right hi (sq_nonneg ‖parallel f p - parallel f q‖),
      h₁,h₂,sq_nonneg ‖logGradient f p.2‖]
  have hi : 1 ≤ ρ*(2*surplus j₀ q) := hq.trans
    (mul_le_mul_of_nonneg_left (by unfold surplus; linarith only [h]) hρ)
  linarith only [near_increment f p q,h₁,mul_le_mul_of_nonneg_right hi (sq_nonneg ‖PowerWeight.Retained.increment f p q‖)]

def scaled (ρ : ℝ) (f : Velocity → ℝ) (x : Event) := ρ * PowerWeight.Retained.cost j₀ f x

theorem scaled_meas (hf : LogSlice f c C a A L) (ρ : ℝ) (S : Shell) :
    Measurable (sectionAt (scaled j₀ ρ f) S) :=
  ((PowerWeight.Retained.measurable_cost j₀ hf).const_mul ρ).comp
    (((at_cont S).measurable.comp measurable_fst).prodMk measurable_snd)

end Polynomial
end Nested.Endpoint
end Fisher.LocalCap
end FengWangKac.Boltzmann
