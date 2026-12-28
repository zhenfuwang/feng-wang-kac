import FengWangKac.BoltzmannCoerciveMeasurable

/-! # Finite hard sphere entropy production for measurable Gaussian data -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace HardRelaxation
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x y z x' y' z' U B' N P Q Y₀ η δ₀ μ₀ ξ ρ θ₀ h₀ k₀ : ℝ}
variable {u₀ u₁ v₀ v₁ w₀ w₁ z₀ z₁ : ℝ} {e : Event} {h : Velocity → ℝ}
variable {zv : Velocity} {seq : ℕ → Velocity → ℝ}

theorem log_product (hf : TwoGaussians f c C a A) (p : Pair) :
    log (product f f p) ∈ Icc (2*log c-A*energy p) (2*log C) := by
  have hl := log_le_log (mul_pos (pow_pos hf.lower_pos 2) (exp_pos _)) (hf.pair_lower p)
  rw [log_mul (pow_pos hf.lower_pos 2).ne' (exp_pos _).ne',log_pow,log_exp] at hl
  have hu := log_le_log (mul_pos (hf.pos p.1) (hf.pos p.2)) (mul_le_mul (hf.upper_const _)
    (hf.upper_const _) (hf.pos _).le hf.upper_pos.le)
  rw [log_mul hf.upper_pos.ne' hf.upper_pos.ne'] at hu
  unfold product
  constructor
  · unfold product at hl
    push_cast at hl
    linarith only [hl]
  linarith only [hu]

theorem product_distance (hf : TwoGaussians f c C a A) (e : Event) :
    distance (product f f (after e)) (product f f (before e)) ≤
      2 * logCost c C A * pairSize (before e) := by
  obtain ⟨hu,hu'⟩ := log_product hf (after e)
  obtain ⟨hv,hv'⟩ := log_product hf (before e)
  rw [show energy (after e) = energy (before e) from energy_outgoing _ _] at hu
  have hs := mul_nonneg hf.logCost_pos.le (energy_nonneg (before e))
  have ha := mul_nonneg (abs_nonneg (log C-log c)) (energy_nonneg (before e))
  unfold logCost at hs ⊢
  unfold pairSize
  apply abs_le.mpr
  constructor <;> linarith only [hu,hu',hv,hv',hs,ha,hf.exponent,le_abs_self (log C-log c)]

theorem cost_bound (hf : TwoGaussians f c C a A) (hp : PositiveDensity f) (e : Event) :
    cost f e ≤ (2*C^2*logCost c C A) * (pairBell a (before e) * pairSize (before e)^2) := by
  have hd := (contrast_linear (product_pos hp (after e)) (product_pos hp (before e))).trans
    (mul_le_mul (max_le (hf.outgoing_upper e) (hf.pair_upper (before e))) (product_distance hf e)
      (distance_nonneg _ _) (mul_nonneg (sq_nonneg _) (exp_pos _).le))
  exact (mul_le_mul (speed_pair _) hd (dissipation_positive hp e)
    (pairSize_pos _).le).trans_eq (by ring)

theorem cost_int (hf : TwoGaussians f c C a A) (hp : PositiveDensity f) (hm : Measurable f) :
    Integrable (cost f) events := by
  refine (((gaussian_pair_power 2 hf.decay).const_mul
    (2*C^2*logCost c C A)).comp_fst surface).mono' (cost_measurable hm).aestronglyMeasurable
      (ae_of_all _ fun e => ?_)
  rw [Real.norm_of_nonneg (cost_nonneg hp e)]
  exact cost_bound hf hp e

end HardRelaxation

end FengWangKac.Boltzmann
