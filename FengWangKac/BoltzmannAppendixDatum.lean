import FengWangKac.BoltzmannLongTheorem

/-! # The pointwise initial hypotheses for general very soft data -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x₀ y₀ z ξ η : Velocity} {h h₀ g₀ f₀ : Velocity → ℝ}
variable {D' U U' V₀ B' σ₀ σ₁ α₀ L₀ L₁ L₂ R₀ t₀ T₀ : ℝ}
variable {k₀ m₀ j₀ : ℕ} {u₀ : ℝ → Velocity → ℝ}

/-- Initial hypotheses in the very soft theorem. No relation between
upper and lower Gaussian exponents is required. -/
structure Datum (f : Velocity → ℝ) (C a L : ℝ) : Prop where
  density : PositiveDensity f
  smooth : ContDiff ℝ 2 f
  amplitude : 0 < C
  decay : 0 < a
  nonneg : 0 ≤ L
  upper : ∀ v, f v ≤ bell C a v
  first : ∀ v, ‖fderiv ℝ (logDensity f) v‖ ≤ L * bracket v
  second : ∀ v, ‖fderiv ℝ (fderiv ℝ (logDensity f)) v‖ ≤ L * bracket v^2

theorem Datum.logarithm (hf : Datum f C a L) : ContDiff ℝ 2 (logDensity f) :=
  hf.smooth.log fun v => (hf.density.pos v).ne'

theorem Datum.control (hf : Datum f C a L) : LogControl f L :=
  LogControl.of_second hf.nonneg hf.logarithm hf.first hf.second

theorem lower_of_segment (hd : PositiveDensity f) (hl : LogControl f L) (v : Velocity) :
    bell (f 0 * exp (-L)) (L+1) v ≤ f v := by
  have hh := hl.increment (linearEnergy_one v)
    (v := 0) (by show linearEnergy 0 ≤ linearEnergy v; simp [linearEnergy])
    (w := v) (show linearEnergy v ≤ linearEnergy v from le_rfl)
  rw [zero_sub,norm_neg] at hh
  have he : √(linearEnergy v) * ‖v‖ ≤ linearEnergy v := by
    have hv : ‖v‖ ≤ √(linearEnergy v) :=
      Real.le_sqrt_of_sq_le (by unfold linearEnergy; linarith)
    exact (mul_le_mul_of_nonneg_left hv (Real.sqrt_nonneg _)).trans_eq
      (Real.mul_self_sqrt (linearEnergy_pos v).le)
  have hx := (le_abs_self _).trans hh
  rw [mul_assoc] at hx
  have hb := hx.trans (mul_le_mul_of_nonneg_left he hl.nonneg)
  unfold linearEnergy logDensity at hb
  rw [bell,← Real.exp_log (hd.pos 0),← Real.exp_log (hd.pos v),← exp_add,← exp_add,
    Real.exp_le_exp]
  linarith [sq_nonneg ‖v‖]

theorem Datum.slice (hf : Datum f C a L) :
    LogSlice f (f 0 * exp (-L)) C a (L+1) L :=
  ⟨hf.density,⟨mul_pos (hf.density.pos 0) (exp_pos _),hf.amplitude,hf.decay,
    add_pos_of_nonneg_of_pos hf.nonneg one_pos,lower_of_segment hf.density hf.control,
    hf.upper⟩,hf.control⟩

end Appendix

end FengWangKac.Boltzmann
