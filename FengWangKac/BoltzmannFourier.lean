import FengWangKac.BoltzmannGainLaw
import Mathlib.MeasureTheory.Measure.CharacteristicFunction

/-! # Fourier tests in the negative phase convention and splitting of the frequencies -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p q : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : ℝ → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν ρ : Measure Velocity} {I : Finset (Fin n)}
open Sums
variable {P Q : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m m' : ℝ → Measure Velocity} {U : Velocity → ℝ}

def phase (r : ℝ) := Complex.exp ((↑(-r) : ℂ)*Complex.I)

def wave (ξ v : Velocity) := phase ⟪v,ξ⟫_ℝ

def fourier (μ : Measure Velocity) (ξ : Velocity) := ∫ v, wave ξ v ∂μ

def splitFreq (ξ : Velocity) (σ : Direction) := outgoing (ξ,0) σ

theorem phase_norm (r : ℝ) : ‖phase r‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem wave_norm (ξ v : Velocity) : ‖wave ξ v‖ = 1 := phase_norm _

theorem phase_add (s t : ℝ) : phase (s+t) = phase s * phase t := by
  simp only [phase,neg_add,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem continuous_wave (ξ : Velocity) : Continuous (wave ξ) := by
  unfold wave phase
  fun_prop

theorem integrable_wave [IsFiniteMeasure μ] (ξ : Velocity) : Integrable (wave ξ) μ :=
  Integrable.of_bound (continuous_wave ξ).aestronglyMeasurable 1
    (ae_of_all _ fun v => (wave_norm ξ v).le)

theorem fourier_charFun (μ : Measure Velocity) (ξ : Velocity) :
    fourier μ ξ = charFun μ (-ξ) := by
  simp only [fourier,wave,phase,charFun_apply,inner_neg_right]

theorem fourier_norm [IsProbabilityMeasure μ] (ξ : Velocity) : ‖fourier μ ξ‖ ≤ 1 := by
  rw [fourier_charFun]
  exact norm_charFun_le_one _

theorem fourier_zero [IsProbabilityMeasure μ] : fourier μ 0 = 1 := by
  simp [fourier_charFun]

theorem fourier_conv [IsFiniteMeasure μ] [IsFiniteMeasure ν] (ξ : Velocity) :
    fourier (μ ∗ ν) ξ = fourier μ ξ * fourier ν ξ := by
  simp only [fourier_charFun,charFun_conv]

theorem fourier_ext [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ ξ, fourier μ ξ = fourier ν ξ) : μ = ν := by
  apply Measure.ext_of_charFun
  funext ξ
  simpa only [fourier_charFun,neg_neg] using h (-ξ)

theorem split_energy (ξ : Velocity) (σ : Direction) :
    ‖(splitFreq ξ σ).1‖^2 + ‖(splitFreq ξ σ).2‖^2 = ‖ξ‖^2 := by
  change energy (outgoing (ξ,0) σ) = _
  rw [energy_outgoing]; simp [energy]

theorem wave_pair (p q : Pair) :
    phase (pairDot q p) = wave q.1 p.1 * wave q.2 p.2 := by
  rw [pairDot,phase_add,real_inner_comm p.1,real_inner_comm p.2]
  rfl

theorem wave_gain (hb : b.Cutoff) (ξ : Velocity) (p : Pair) :
    gainTest b (wave ξ) p = ∫ σ,
      wave (splitFreq ξ σ).1 p.1 * wave (splitFreq ξ σ).2 p.2 ∂angleLaw b (incoming (ξ,0)) := by
  unfold wave
  rw [gainTest_dual hb]
  exact integral_congr_ae (ae_of_all _ fun _ => wave_pair _ _)

end FengWangKac.Boltzmann
