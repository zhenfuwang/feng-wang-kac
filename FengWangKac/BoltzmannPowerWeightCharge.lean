import FengWangKac.BoltzmannPowerWeightAction
import FengWangKac.BoltzmannPowerWeightScore

/-! # Bounding the partner factor by the corresponding moment and unweighted information -/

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
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {ξ η z y p₁ p₂ q₁ q₂ : Velocity} {e d₀ e' : Direction} {r' Λ U J₀ B₀ K₀ D₀ : ℝ}
variable {x₀ x₁ x₂ : Event} {m₀ : ℕ} {h : Velocity → ℝ}
variable {P P' : Event → ℝ} {q₀ : Pair} {S₀ : Shell} {F₀ : Frame} {x₃ : Spin}
variable {G₀ G₁ G₂ : Velocity →L[ℝ] ℝ} {ι : Type*} [MeasurableSpace ι] {π₀ : Measure ι}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {φ φ₀ : Velocity → Velocity} {s₀ d₁ d₂ : ℝ} {i₀ : Fin 3}
variable {rates : ℕ → Rate} {χ : Direction → ℝ} {P₀ : Pair → ℝ}
namespace PowerWeight
open Approximation
variable {seq seq' : ℕ → Velocity → ℝ}
variable {m : ℕ}
variable (j₀ : ℕ)
open Weighted
variable {X₀ Y₀ : ℝ}

theorem partner_control (hf : Datum f C a L) (γ : ℝ) :
    partnerMean j₀ γ f ≤ radialPrice γ * (1 + information f)^3 * (1 + Relaxation.moment (2*(j₀+1)) f)^3 := by
  let X := ∫ v, energyDensity (amplitude f) v
  let Y := Relaxation.moment (2*(j₀+1)) f
  let Z := ∫ z, localPower (reduced γ) z
  let A := (1+4*X)^3
  let B := (1+Y)^3
  have hX : 0 ≤ X := integral_nonneg fun _ => sq_nonneg _
  have hY : 0 ≤ Y := Relaxation.moment_nonneg hf.density _
  have hZ : 0 ≤ Z := integral_nonneg (localPower_nonneg _)
  have hA : 1 ≤ A := one_le_pow₀ (by linarith)
  have hB : 1 ≤ B := one_le_pow₀ (by linarith)
  have he : 1+Y ≤ B := le_self_pow₀ (by linarith) (by decide)
  have hw : X^3 ≤ A := pow_le_pow_left₀ hX (by linarith) _

  have hh : B ≤ A*B := le_mul_of_one_le_left (zero_le_one.trans hB) hA
  have hq : A ≤ A*B := le_mul_of_one_le_right (zero_le_one.trans hA) hB
  have hs := mul_le_mul_of_nonneg_left (hw.trans hq) (show 0 ≤ sobolevFactor^6 by positivity)
  have hz := le_mul_of_one_le_right hZ (hA.trans hq)
  change Y + (Z + 1 + sobolevFactor^6 * X^3) ≤ (1 + Z + sobolevFactor^6) * A * B
  linarith only [hs,hz,he,hh]

theorem single_charge (hf : Datum f C a L) (hγ : VerySoft γ) (hk : 0 ≤ K) :
    K * (∫ p, Weighted.weightedCost f (penalty j₀) γ p) ≤ charge j₀ ((2*factor j₀)*K*radialPrice γ) 3 f := by
  have hi := info_nonneg j₀ f
  refine (mul_le_mul_of_nonneg_left (total_cost j₀ hf hγ) hk).trans ?_
  have hp := mul_le_mul_of_nonneg_right (partner_control j₀ hf γ) hi
  have hh : 0 ≤ radialPrice γ * (1 + information f)^3 * (1 + Relaxation.moment (2*(j₀+1)) f)^3 := by
    have hP := radialPrice_pos γ
    have hm := Relaxation.moment_nonneg hf.density (2*(j₀+1))
    have hx : 0 ≤ information f :=
      mul_nonneg (by norm_num) (integral_nonneg fun _ => sq_nonneg _)
    positivity
  unfold charge
  have hF := factor_pos j₀
  linarith only [mul_le_mul_of_nonneg_left hp (mul_nonneg hF.le hk),mul_nonneg (mul_nonneg hF.le hk) hh]

end PowerWeight
end Fisher
end FengWangKac.Boltzmann
