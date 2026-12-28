import FengWangKac.BoltzmannFisherParts
import FengWangKac.BoltzmannLongInformation

/-! # A supporting functional for Fisher information on smooth positive densities -/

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

def information (f : Velocity → ℝ) := 4 * ∫ v, energyDensity (amplitude f) v

theorem pointwise_gap (f : Velocity → ℝ) (hg : Datum g C' a' L') (v : Velocity) :
    4 * energyDensity (amplitude g) v - linearization f g v =
      g v * ‖logGradient g v - logGradient f v‖^2 := by
  have he : ⟪logGradient g v,logGradient f v⟫_ℝ =
      fderiv ℝ (logDensity g) v (logGradient f v) := representative_eval _ _
  rw [amplitude_energy hg.slice,linearization,action,density_derivative hg.density.pos hg.control.diff]
  simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,norm_sub_sq_real,he,score_norm]
  ring

theorem support (hf : Datum f C a L) (hg : Datum g C' a' L') :
    (∫ v, potential f v * g v) ≤ information g := by
  rw [potential_integral hf (density_domain hg),information,← integral_const_mul]
  refine integral_mono ((density_domain hg).tested (information_test hf))
    ((amplitude_energy_int hg.slice).const_mul _) (fun v => ?_)
  apply sub_nonneg.mp
  change 0 ≤ 4 * energyDensity (amplitude g) v - linearization f g v
  rw [pointwise_gap f hg]
  exact mul_nonneg (hg.density.pos _).le (sq_nonneg _)

theorem contact (hf : Datum f C a L) : (∫ v, potential f v * f v) = information f := by
  rw [potential_integral hf (density_domain hf),information,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun v => Eq.symm (sub_eq_zero.mp ?_))
  rw [pointwise_gap f hf,sub_self,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero]

end Fisher

end FengWangKac.Boltzmann
