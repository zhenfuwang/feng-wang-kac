import FengWangKac.BoltzmannLongExhaust

/-! # The uniform cubic estimate follows from the Fisher information bound -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace LongTime
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}

theorem cube_integrable (hf : LogSlice f c C a A L) : Integrable (fun v => f v^3) := by
  have hh := Spread.background hf
  refine (hf.density.integrable.const_mul (C^2)).mono'
    (hf.continuous.pow 3).aestronglyMeasurable ?_
  filter_upwards with v
  have hp := hh.nonneg v
  rw [Real.norm_of_nonneg (by positivity),pow_succ]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp (hh.bound v) 2) hp

theorem amplitude_sq (hf : PositiveDensity f) (v : Velocity) :
    ‖amplitude f v‖^2 = f v := by
  rw [amplitude,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (hf.pos v).le]

theorem amplitude_sixth (hf : PositiveDensity f) (v : Velocity) :
    ‖amplitude f v‖^6 = f v^3 := by
  rw [show 6 = 2*3 by decide,pow_mul,amplitude_sq hf]

theorem cubic_of_energy (hf : LogSlice f c C a A L)
    (he : Expected volume (energyDensity (amplitude f)) B) :
    Expected volume (fun v => f v^3) (sobolevFactor^6 * B^3) := by
  have hg := amplitude_c1 hf
  have hi : Integrable (fun v => ‖amplitude f v‖^2) := by
    simp_rw [amplitude_sq hf.density]
    exact hf.density.integrable
  have hj : Integrable (fun v => ‖amplitude f v‖^6) := by
    simp_rw [amplitude_sixth hf.density]
    exact cube_integrable hf
  have hq := sixth_limit hg hj
  simp_rw [amplitude_sixth hf.density] at hq
  have hm := ((energy_limit hg hi he.integrable).pow 3).const_mul (sobolevFactor^6)
  refine ⟨cube_integrable hf,(le_of_tendsto_of_tendsto hq hm
    (Eventually.of_forall fun j => compact_sobolev (truncated_c1 hg j)
      (truncated_compact _ _))).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (integral_nonneg fun _ => sq_nonneg _) he.le 3) (by positivity)

theorem FisherBound.cubic (h : FisherBound u B) (hu : Regular b γ u) :
    CubicBound u (sobolevFactor^6 * B^3) := by
  intro t ht
  obtain ⟨_,_,_,_,_,hf⟩ := hu.slice (zero_le_one.trans ht)
  exact cubic_of_energy hf (h t ht)

end LongTime

end FengWangKac.Boltzmann
