import FengWangKac.BoltzmannStaticLog

/-! # A relative entropy comparison retaining the signed energy term -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Late
open Continuation Continuation.PairLimit
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {m : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n} {Z : ∀ n, ℝ → State n}
variable {seq : ℕ → Velocity → ℝ} {ι : Type*} {φ : ℕ → ℕ} {h : Velocity → ℝ}
variable {I J B' : ℝ}
variable {ρ : Velocity → ℝ} {q₁ : Velocity → ℝ} {q₂ H : Pair → ℝ}
variable {hf : PositiveDensity f} {hg : PositiveDensity g}
variable {E : Type*} [MeasurableSpace E] {π₀ : Measure E}
variable {D₀ : Jump π₀} {y : E → ℝ} {U : E × Direction → ℝ} {P : Event → ℝ}
open ParticleFI ParticleFI.Marginal
variable {a₀ j₀ k₀ n₀ : ℕ} {i₀ i₁ : Fin m}
variable {e : Fin j₀ ⊕ Fin m ≃ Fin n}
open Continuation.Viscosity Continuation.Viscosity.Comparison
namespace Static
variable {x₀ y₀ w₀ z₀ H₁ P₀ D₁ Q₁ S₀ m₀ : ℝ} {k₁ : ℕ} {ξ η : Velocity → ℝ}

theorem tail_weight (hw : 0 ≤ w₀) (hR : 0 < R)
    (hx : 0 ≤ x₀) (hy : x₀ ≤ y₀) (m : ℕ) :
    w₀ * (y₀-x₀) ≤ R * (y₀-x₀) + (1/R^m)*(w₀^(m+1)*y₀) := by
  have hp := hx.trans hy
  rcases le_total w₀ R with hl|hl
  · exact (mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr hy)).trans
      (le_add_of_nonneg_right (by positivity))
  refine le_add_of_nonneg_of_le (mul_nonneg hR.le (sub_nonneg.mpr hy)) ?_
  refine (mul_le_mul_of_nonneg_left (sub_le_self _ hx) hw).trans ?_
  rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR.le hl m) (by positivity)).trans_eq ?_
  ring

theorem scalar (hx : 0 ≤ x₀) (hy : 0 < y₀) (hw : 0 ≤ w₀) (hC : 0 ≤ C)
    (hf : -log y₀ ≤ C*w₀) (hR : 1 ≤ R) (m : ℕ) :
    x₀ * log (x₀/y₀) ≤
      (logCost m / R^m) * (x₀ * √x₀) + (C/R^m) * (w₀^(m+1)*y₀) +
        ((2+C)*R) * |x₀-y₀| + C*(w₀*x₀ - w₀*y₀) := by
  have hR' := zero_lt_one.trans_le hR
  have hp := logCost_pos m
  rcases le_total x₀ y₀ with h|h
  · have ht : x₀ * log (x₀/y₀) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hx
      (Real.log_nonpos (by positivity) ((div_le_one hy).mpr h))
    have hh := mul_le_mul_of_nonneg_left (tail_weight hw hR' hx h m) hC
    have h₁ : 0 ≤ logCost m / R^m * (x₀ * √x₀) := by positivity
    rw [abs_of_nonpos (sub_nonpos.mpr h)]
    simp only [div_eq_mul_inv] at hh ht h₁ ⊢
    linarith only [ht,hh,h₁,mul_nonneg hR'.le (sub_nonneg.mpr h)]
  have hx' := hy.trans_le h
  have h₁ := mul_le_mul_of_nonneg_right
    (Real.log_le_sub_one_of_pos (div_pos hx' hy)) hy.le
  rw [sub_mul,div_mul_cancel₀ _ hy.ne',one_mul] at h₁
  have h₂ : log (x₀/y₀) ≤ R + logCost m / R^m * √x₀ + C*w₀ := by
    rw [Real.log_div hx'.ne' hy.ne']
    linarith only [log_truncate hx' hR' m,hf]
  have h₃ := mul_le_mul_of_nonneg_right h₂ (sub_nonneg.mpr h)
  have h₄ := mul_le_mul_of_nonneg_right
    (show 1 ≤ R+C*R from hR.trans (le_add_of_nonneg_right (by positivity)))
    (sub_nonneg.mpr h)
  have h₅ : 0 ≤ logCost m / R^m * √x₀ * y₀ := by positivity
  have h₆ : 0 ≤ C/R^m * (w₀^(m+1)*y₀) := by positivity
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  linarith only [h₁,h₃,h₄,h₅,h₆]

end Static
end Late
end FengWangKac.Boltzmann
