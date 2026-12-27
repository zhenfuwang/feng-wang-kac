import FengWangKac.BoltzmannMaxwellWeakLaw
import FengWangKac.BoltzmannWaveTests
import FengWangKac.BoltzmannGainComparison

/-! # Real and imaginary components of the Bobylev equation -/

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
variable {μ : Measure Velocity} {ν ρ : Measure Velocity} {I : Finset (Fin n)}
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m m' : ℝ → Measure Velocity} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}

def cosWave (ξ v : Velocity) := (wave ξ v).re
def sinWave (ξ v : Velocity) := (wave ξ v).im

theorem cosWave_test (ξ : Velocity) :
    TestBound (cosWave ξ) (waveWeight ξ) ∧ Curvature (cosWave ξ) (4*‖ξ‖^2) :=
  wave_tests (J := Complex.reCLM) (fun z => (Real.norm_eq_abs _).trans_le
    (Complex.abs_re_le_norm z)) ξ

theorem sinWave_test (ξ : Velocity) :
    TestBound (sinWave ξ) (waveWeight ξ) ∧ Curvature (sinWave ξ) (4*‖ξ‖^2) :=
  wave_tests (J := Complex.imCLM) (fun z => (Real.norm_eq_abs _).trans_le
    (Complex.abs_im_le_norm z)) ξ

theorem wave_integral_re [IsFiniteMeasure μ] (ξ : Velocity) :
    meanTest μ (cosWave ξ) = (fourier μ ξ).re :=
  (Complex.reCLM.integral_comp_comm (integrable_wave (μ := μ) ξ))

theorem wave_integral_im [IsFiniteMeasure μ] (ξ : Velocity) :
    meanTest μ (sinWave ξ) = (fourier μ ξ).im :=
  (Complex.imCLM.integral_comp_comm (integrable_wave (μ := μ) ξ))

theorem wave_integral [IsFiniteMeasure μ] (ξ : Velocity) :
    (↑(meanTest μ (cosWave ξ)) : ℂ) + ↑(meanTest μ (sinWave ξ))*Complex.I =
      fourier μ ξ := by
  rw [wave_integral_re,wave_integral_im,Complex.re_add_im]

def fourierRate (b : Angular) (μ : Measure Velocity) (ξ : Velocity) :=
  (↑(weakRate b μ (cosWave ξ)) : ℂ) + ↑(weakRate b μ (sinWave ξ))*Complex.I

theorem fourierRate_cutoff [IsProbabilityMeasure μ] (hb : b.Cutoff) (ξ : Velocity) :
    fourierRate b μ ξ =
      b.mass • (transformedGain b (fourier μ) (fourier μ) ξ - fourier μ ξ) := by
  haveI := gainLaw_prob (μ := μ) (ν := μ) hb
  have h₁ := (cosWave_test ξ).1
  have h₂ := (sinWave_test ξ).1
  rw [fourierRate,weakRate_cutoff hb h₁.smooth.continuous h₁.value,
    weakRate_cutoff hb h₂.smooth.continuous h₂.value,← fourier_gain hb,
    ← wave_integral (μ := gainLaw b μ μ),← wave_integral (μ := μ),Complex.real_smul]
  simp only [Complex.ofReal_mul,Complex.ofReal_sub]
  ring

theorem fourierRate_error [IsProbabilityMeasure μ] (hb : b.Folded)
    (hle : ∀ s, b₁ s ≤ b s) (hm : HasEnergy μ) (ξ : Velocity) :
    ‖fourierRate b μ ξ - fourierRate b₁ μ ξ‖ ≤
      96*temperature μ*(b.betaTwo-b₁.betaTwo)*‖ξ‖^2 := by
  obtain ⟨hc,hc'⟩ := cosWave_test ξ
  obtain ⟨hs,hs'⟩ := sinWave_test ξ
  rw [fourierRate,fourierRate,add_sub_add_comm,← sub_mul,← Complex.ofReal_sub,
    ← Complex.ofReal_sub]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real]
  refine (add_le_add (hc'.rate_error hc.smooth hb hle hm)
    (hs'.rate_error hs.smooth hb hle hm)).trans_eq ?_
  ring

end FengWangKac.Boltzmann
