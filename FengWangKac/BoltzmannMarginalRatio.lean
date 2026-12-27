import FengWangKac.BoltzmannGainSplit

/-! # Estimating the gain-to-density ratio by the logarithmic time derivative -/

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
variable {μ : Measure Velocity} {ν : Measure Velocity} {ρ : ℝ} {I : Finset (Fin n)}
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m d₀ ρ₀ : ℝ} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}
variable {H : Velocity → ℝ} {x₁ y₁ : ℝ}
variable {α ν₀ β₀ μ₀ θ₀ a₀ b₀ : ℝ} {β : ℝ → ℝ}
variable {h : Velocity → ℝ} {p' : Pair}
open Sums
open Sharp.Rosenthal
variable {Z Y : Configuration n → ℝ} {B₀ : ℝ} {J : Pair → ℝ}
variable {ζ : Fin n → Fin n → Configuration n → ℝ}
variable {rate source : ℝ → ℝ}

def lossCoefficient (L C a B K : ℝ) := lossScale L C a B * fluxEnvelopeMass (a/2) + K

theorem lossCoefficient_nonneg (hl : 0 ≤ L) (hC : 0 ≤ C) (ha : 0 < a) (hB : 0 ≤ B)
    (hk : 0 ≤ K) : 0 ≤ lossCoefficient L C a B K := by
  have hp := fluxEnvelopeMass_nonneg (half_pos ha)
  unfold lossCoefficient lossScale
  positivity

theorem LogSlice.marginal_control (h : LogSlice f c C a A L) (hγ : VerySoft γ) (hb : b.Folded)
    (ht : (largePart (full b γ) τ).pair.Bounded K) (v : Velocity) :
    marginalRatio (largePart (full b γ) τ) f v ≤
      (f v)⁻¹*softQ b γ f v + lossCoefficient L C a b.betaTwo K * linearEnergy v := by
  have hi := h.density_finite hb (W := full b γ) (fun _ => le_rfl) hγ v
  have hj := (fluxEnvelope_integrable (half_pos h.bounds.decay) v).const_mul
    (f v*(lossScale L C a b.betaTwo*linearEnergy v))
  have hk := h.density.integrable.const_mul (K*f v)
  have hy := integral_mono (h.gain_row ht v) ((hi.add'' hj).add'' hk) (h.gain_control hγ hb ht v)
  rw [integral_add (hi.add'' hj) hk,integral_add hi hj,integral_const_mul,
    integral_fluxEnvelope (half_pos h.bounds.decay),integral_const_mul,h.density.mass,
    densityProjection_eq] at hy
  have hp := h.density.pos v
  rw [marginalRatio,div_le_iff₀ hp,add_mul,inv_mul_eq_div,div_mul_cancel₀ _ hp.ne']
  unfold gainMarginal softQ lossCoefficient
  linarith only [hy,mul_le_mul_of_nonneg_right (linearEnergy_one v)
    (mul_nonneg ht.nonneg hp.le)]

theorem ratio_of_part (h : LogSlice f c C a A L) (hw : W.pair.Bounded K)
    (hd : ∀ z, W' z ≤ W z) (v : Velocity) :
    marginalRatio W' f v ≤ marginalRatio W f v :=
  div_le_div_of_nonneg_right (integral_mono (h.gain_row (Rate.bounded_of_le hw hd) v)
    (h.gain_row hw v) (fun w => h.gain_mono hw hd (v,w))) (h.density.pos v).le

def logOscillation (c C A : ℝ) := |log C| + |log c| + A

theorem logOscillation_nonneg (c C : ℝ) (ha : 0 ≤ A) :
    0 ≤ logOscillation c C A := by unfold logOscillation; positivity

theorem log_change (hf : TwoGaussians f c C a A) (hg : TwoGaussians h c C a A)
    (v : Velocity) :
    log (f v) - log (h v) ≤ logOscillation c C A * linearEnergy v := by
  have hp := log_le_log (hf.pos v) (hf.upper_const v)
  have he := log_le_log (mul_pos hg.lower_pos (exp_pos _)) (hg.lower v)
  rw [Real.log_mul hg.lower_pos.ne' (exp_pos _).ne',log_exp] at he
  unfold logOscillation linearEnergy
  linarith only [hp,he,le_abs_self (log C),neg_le_abs (log c),hg.exponent,
    mul_nonneg (abs_nonneg (log c)) (sq_nonneg ‖v‖),
    mul_nonneg (abs_nonneg (log C)) (sq_nonneg ‖v‖)]

end FengWangKac.Boltzmann
