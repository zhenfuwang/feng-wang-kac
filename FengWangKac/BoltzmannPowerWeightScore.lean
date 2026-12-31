import FengWangKac.BoltzmannPowerWeightPartners

/-! # Linear dependence on the polynomial Fisher information -/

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

def scoreAmount (f : Velocity → ℝ) (v : Velocity) :=
  weight j₀ v * f v * ‖logGradient f v‖^2

theorem scoreAmount_nonneg (hf : PositiveDensity f) (v : Velocity) :
    0 ≤ scoreAmount j₀ f v := mul_nonneg
  (mul_nonneg (weight_pos j₀ _).le (hf.pos _).le) (sq_nonneg _)

theorem scoreAmount_int (hf : Datum f C a L) : Integrable (scoreAmount j₀ f) := by
  have hi := (Relaxation.weight_int hf.slice (by omega : 0 < 2*(j₀+2))).const_mul (L^2)
  have hm : Measurable (scoreAmount j₀ f) :=
    ((weight_continuous j₀).measurable.mul hf.smooth.continuous.measurable).mul
      ((measurable_score hf).norm.pow_const (2:ℕ))
  refine hi.mono' hm.aestronglyMeasurable (ae_of_all _ fun v => ?_)
  rw [Real.norm_of_nonneg (scoreAmount_nonneg j₀ hf.density _),scoreAmount]
  refine (mul_le_mul_of_nonneg_left (score_square hf.control v)
    (mul_nonneg (weight_pos j₀ v).le (hf.density.pos _).le)).trans_eq ?_
  rw [Relaxation.weight,weight,pow_mul,bracket_sq,linearEnergy]
  ring

theorem scoreAmount_eq (hf : Datum f C a L) : (∫ v, scoreAmount j₀ f v) = info j₀ f := by
  rw [info,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  dsimp only
  rw [scoreAmount,score_norm,amplitude_energy hf.slice]
  ring

def portion (γ : ℝ) (f : Velocity → ℝ) (p : Pair) :=
  pairMultiplier j₀ γ p * product f f p * ‖logGradient f p.1‖^2

theorem portion_nonneg (hf : PositiveDensity f) (p : Pair) (γ : ℝ) :
    0 ≤ portion j₀ γ f p := by
  have hw := penalty_nonneg j₀ p
  have hv := hf.pos p.1
  have hu := hf.pos p.2
  have hr := speed_nonneg p
  unfold portion pairMultiplier product
  positivity

theorem portion_meas (hf : Datum f C a L) (γ : ℝ) : Measurable (portion j₀ γ f) := by
  have hs := continuous_speed.measurable
  have hh := measurable_score hf
  have hp := hf.smooth.continuous.measurable
  have hw := (penalty_meas j₀)
  unfold portion pairMultiplier product
  fun_prop

theorem split_cost (γ : ℝ) (f : Velocity → ℝ) (p : Pair) :
    Weighted.weightedCost f (penalty j₀) γ p = portion j₀ γ f p + portion j₀ γ f p.swap := by
  simp only [portion,pairMultiplier,Weighted.weightedCost,(penalty_swap j₀),speed_swap,product,
    squares,Prod.fst_swap,Prod.snd_swap]
  ring

theorem portion_int (hf : Datum f C a L) (hγ : VerySoft γ) : Integrable (portion j₀ γ f) := by
  refine (cost_int j₀ hf hγ).mono' (portion_meas j₀ hf _).aestronglyMeasurable
    (ae_of_all _ fun p => ?_)
  rw [Real.norm_of_nonneg (portion_nonneg j₀ hf.density p _),(split_cost j₀)]
  exact le_add_of_nonneg_right (portion_nonneg j₀ hf.density _ _)

theorem portion_exp (hf : Datum f C a L) (hγ : VerySoft γ) (v : Velocity) :
    Expected volume (fun w => portion j₀ γ f (v,w)) ((factor j₀)*scoreAmount j₀ f v * partnerMean j₀ γ f) := by
  have hk := (factor_pos j₀)
  have hn := scoreAmount_nonneg j₀ hf.density v
  refine ((partner_expected j₀ hf hγ v).scale (show 0 ≤ (factor j₀) * scoreAmount j₀ f v by positivity)).mono
    ((portion_meas j₀ hf _).comp measurable_prodMk_left)
    (fun w => portion_nonneg j₀ hf.density (v,w) _) ?_
  intro w
  have he := mul_le_mul_of_nonneg_right (partner_pointwise j₀ hf.density hγ v w)
    (mul_nonneg (hf.density.pos v).le (sq_nonneg ‖logGradient f v‖))
  simp only [portion,scoreAmount,product]
  linarith only [he]

theorem total_cost (hf : Datum f C a L) (hγ : VerySoft γ) :
    (∫ p, Weighted.weightedCost f (penalty j₀) γ p) ≤ (2 * factor j₀) * partnerMean j₀ γ f * info j₀ f := by
  have hi := portion_int j₀ hf hγ
  have hj : Integrable (fun p : Pair => portion j₀ γ f p.swap) :=
    Measure.measurePreserving_swap.integrable_comp_of_integrable hi
  have hs : (∫ p : Pair, portion j₀ γ f p.swap) = ∫ p : Pair, portion j₀ γ f p :=
    integral_preserving Measure.measurePreserving_swap hi.aestronglyMeasurable
  have h₁ : (∫ p, portion j₀ γ f p) ≤ (factor j₀) * info j₀ f * partnerMean j₀ γ f := by
    rw [Measure.volume_eq_prod,integral_prod _ hi]
    have he := integral_mono hi.integral_prod_left
      (((scoreAmount_int j₀ hf).const_mul (factor j₀)).mul_const (partnerMean j₀ γ f))
      (fun v => (portion_exp j₀ hf hγ v).le)
    rwa [integral_mul_const,integral_const_mul,scoreAmount_eq j₀ hf] at he
  simp_rw [(split_cost j₀)]
  rw [integral_add hi hj,hs]
  linarith

end PowerWeight
end Fisher
end FengWangKac.Boltzmann
