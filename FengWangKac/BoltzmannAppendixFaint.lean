import FengWangKac.BoltzmannAppendixSeparateForms

/-! # A common Gaussian majorant and the velocity thresholds for the far-angle split -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
namespace Regularized
namespace Transport
open Higher HigherBernstein Bernstein Decay
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x₀ y₀ z ξ η : Velocity} {h h₀ g₀ f₀ : Velocity → ℝ}
variable {D' U U' V₀ B' σ₀ σ₁ α₀ L₀ L₁ L₂ R₀ t₀ T₀ : ℝ}
variable {k₀ m₀ j₀ : ℕ} {u₀ : ℝ → Velocity → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ} {rates : ℕ → Rate}
variable {stops : ℕ → ℝ} {φ : ℕ → ℕ}
variable {ρ : Measure ℝ} {Λ Λ₀ P₀ : ℝ} {P : Velocity → ℝ} {I : Word} {j₁ j₂ : Fin 3}
variable {V₁ V₂ V₃ X₀ : Velocity} {F₀ F₁ F₂ : Frame} {x₁ x₂ z₀ : Spin} {r₁ r₂ α₁ α₂ N : ℝ}
variable {a₁ a₂ b₁ b₂ : Velocity} {𝒜 𝒝 : Bilinear} {𝒢 ℋ : Covector}
variable {ζ ι D₀ D₁ D₂ G₀ G₁ G₂ A₀ A₁ A₂ : ℝ}

def faint (C s : ℝ) (w : Velocity) := exp (level C s - s/2 * bracket w^2)

def faintPrice (C s : ℝ) := exp (level C s) * polynomialPrice (s/2) 6

theorem faint_pos (C s : ℝ) (w : Velocity) : 0 < faint C s w := exp_pos _

theorem faintPrice_pos (hs : 0 < s) (C : ℝ) : 0 < faintPrice C s :=
  mul_pos (exp_pos _) (polynomialPrice_pos (half_pos hs) _)

theorem faint_tail (hs : 0 < s) (C : ℝ) (w : Velocity) :
    faint C s w * bracket w^2 ≤ faintPrice C s * tail 4 w := by
  have he : faint C s w ≤ exp (level C s) * exp (-(s/2) * ‖w‖^2) := by
    rw [faint,← exp_add,exp_le_exp,bracket_sq]
    linarith
  refine (mul_le_mul_of_nonneg_right (he.trans (mul_le_mul_of_nonneg_left
    (polynomial_bound (half_pos hs) (4+2) w) (exp_pos _).le)) (sq_nonneg _)).trans_eq ?_
  rw [mul_assoc,mul_assoc,tail_cancel,faintPrice,mul_assoc]

theorem below_faint (hw : Weight f c C s A) (w : Velocity) :
    f w ≤ faint C s w := by
  have he : height C s f w ≥ s/2 * bracket w^2 := by
    linarith only [hw.coercive w,mul_nonneg hw.bounds.decay.le (sq_nonneg (bracket w))]
  rw [height] at he
  exact (exp_log (hw.pos w)).symm.le.trans (exp_le_exp.mpr (by linarith only [he]))

theorem far_tail (hz : 0 < ζ) (hr : Far ζ θ v) (x : Spin) :
    tail 4 (partner v x) ≤ (ζ^2)⁻¹ * allowance v θ x := by
  have he := pow_le_pow_left₀ hz.le (show ζ ≤ θ*bracket v^2 from hr.le) 2
  rw [inv_mul_eq_div,le_div_iff₀ (by positivity : 0 < ζ^2),allowance]
  linarith only [mul_le_mul_of_nonneg_right he (tail_pos 4 (partner v x)).le]

theorem far_faint (hs : 0 < s) (hz : 0 < ζ) (hr : Far ζ θ v) (C : ℝ) (x : Spin) :
    faint C s (partner v x) * bracket (partner v x)^2 ≤
      (faintPrice C s * (ζ^2)⁻¹) * allowance v θ x := by
  rw [mul_assoc]
  exact (faint_tail hs C _).trans
    (mul_le_mul_of_nonneg_left (far_tail hz hr x) (faintPrice_pos hs _).le)

def threshold (c C s A : ℝ) := 2 + 64 * jetScale c C s A / s

theorem threshold_lower (hw : Weight f c C s A) : 2 ≤ threshold c C s A := by
  have hs := hw.bounds.decay
  have hl := zero_lt_one.trans_le (scale_one hw)
  exact le_add_of_nonneg_right (by positivity : 0 ≤ 64*jetScale c C s A/s)

theorem threshold_price (hw : Weight f c C s A) :
    64*jetScale c C s A ≤ s * (threshold c C s A - 1) := by
  have hs := hw.bounds.decay
  unfold threshold
  field_simp
  linarith

end Transport
end Regularized
end Appendix

end FengWangKac.Boltzmann
