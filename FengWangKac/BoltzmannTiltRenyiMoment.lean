import FengWangKac.BoltzmannTiltRenyiGap

/-! # A uniform Rényi moment using only the upper source and lower target Gaussian -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal

namespace FengWangKac.Boltzmann

namespace Matching

variable {n : ℕ} {i j k l : Fin n}
variable {I J : Finset (Fin n)} {M M' : Finset (Fin n × Fin n)} {e e' : Fin n × Fin n}
variable {w v : Fin n × Fin n → ℝ} {p q r s t a b c C R D K L B : ℝ}
open Finset
variable {N m h₀ : ℕ} {u f g : Velocity → ℝ} {T H P Q : Pair → ℝ}
variable {X Y : Configuration n} {x y z : Velocity} {μ : Measure Velocity}
variable {M₀ d δ a₀ A τ ε B₀ : ℝ}
open Sums Sharp.Rosenthal
variable {M d₀ B₁ θ : ℝ} {F G : Configuration n → ℝ}

namespace Tilt
open Uniformization
variable {W W' W₀ : Rate} {γ ν₀ L₀ L₁ L₂ R₀ C₀ A₀ T₀ : ℝ} {β : ℝ → ℝ}
variable {V : Configuration n} {S : Set (Configuration n)}
variable {p₀ : Pair} {σ ω : Direction} {x₀ : State n}
variable {p₁ p₂ : Pair} {v₀ v₁ v₂ w₀ w₁ w₂ : Velocity} {b₀ : Angular}
variable {a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ d₁ d₂ d₃ : ℝ}
open scoped InnerProductSpace NNReal
variable {φ ψ : ℝ → Configuration n → ℝ} {z₀ : State n} {Φ Ψ : Configuration n → ℝ}

structure GaussianComparison (f g : Velocity → ℝ) (c C a A : ℝ) : Prop where
  source : PositiveDensity f
  target : PositiveDensity g
  lower_pos : 0 < c
  upper_pos : 0 < C
  decay : 0 < a
  exponent : 0 < A
  upper : ∀ᵐ v ∂volume, f v ≤ bell C a v
  lower : ∀ᵐ v ∂volume, bell c A v ≤ g v

def order (a A : ℝ) := min 1 (a/(130*A))

def comparisonMoment (c C a r : ℝ) :=
  ∫ v, bell (C*exp (r*(log C-log c))) (a/2) v

theorem order_pos (ha : 0 < a) (hA : 0 < A) : 0 < order a A := by unfold order; positivity

theorem order_le (a A : ℝ) : order a A ≤ 1 := min_le_left _ _

theorem order_small (a : ℝ) (hA : 0 < A) : 65*order a A*A ≤ a/2 := by
  have h := (le_div_iff₀ (by positivity : 0 < 130*A)).mp
    (min_le_right (1:ℝ) (a/(130*A)))
  unfold order
  linarith only [h]

theorem comparisonMoment_nonneg (hC : 0 ≤ C) (c a r : ℝ) : 0 ≤ comparisonMoment c C a r :=
  integral_nonneg fun _ => mul_nonneg (mul_nonneg hC (exp_pos _).le) (exp_pos _).le

theorem GaussianComparison.moment (h : GaussianComparison f g c C a A) (hr : 0 ≤ r)
    (hs : r*A ≤ a/2) :
    Integrable (renyiIntegrand r f g) ∧ renyiMoment r f g ≤ comparisonMoment c C a r := by
  let U := bell (C*exp (r*(log C-log c))) (a/2)
  have hi : Integrable U := (gaussian_integrable_velocity (half_pos h.decay)).const_mul _
  have hm : AEStronglyMeasurable (renyiIntegrand r f g) volume :=
    (h.source.integrable.aemeasurable.mul
      (((h.source.integrable.aemeasurable.div h.target.integrable.aemeasurable).log).const_mul r).exp).aestronglyMeasurable
  have he : renyiIntegrand r f g ≤ᵐ[volume] U := by
    filter_upwards [h.upper,h.lower] with v hv hw
    have hf := log_le_log (h.source.pos v) hv
    have hg := log_le_log (mul_pos h.lower_pos (exp_pos _)) hw
    simp only [bell,log_mul h.upper_pos.ne' (exp_pos _).ne',
      log_mul h.lower_pos.ne' (exp_pos _).ne',log_exp] at hf hg
    have ht : log (f v / g v) ≤ log C - log c + A*‖v‖^2 := by
      rw [log_div (h.source.pos v).ne' (h.target.pos v).ne']
      linarith only [hf,hg,mul_nonneg h.decay.le (sq_nonneg ‖v‖)]
    refine (mul_le_mul_of_nonneg_right hv (exp_pos _).le).trans ?_
    unfold U bell
    rw [mul_assoc,mul_assoc,← exp_add,← exp_add]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) h.upper_pos.le
    linarith only [mul_le_mul_of_nonneg_left ht hr,
      mul_le_mul_of_nonneg_right hs (sq_nonneg ‖v‖)]
  have hj := hi.mono' hm (he.mono fun v hv =>
    (Real.norm_of_nonneg (mul_nonneg (h.source.pos v).le (exp_pos _).le)).trans_le hv)
  exact ⟨hj,integral_mono_ae hj hi he⟩

end Tilt

end Matching

end FengWangKac.Boltzmann
