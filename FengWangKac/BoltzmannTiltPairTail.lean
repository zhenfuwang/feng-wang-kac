import FengWangKac.BoltzmannTiltTail

/-! # The pair tail and truncation error at a fixed observation time -/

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

def tailBudget (R C a : ℝ) := exp (-(a/2*(R^2/2)/2))*linearMoment C a

theorem tailBudget_nonneg (R : ℝ) (hC : 0 ≤ C) (a : ℝ) : 0 ≤ tailBudget R C a :=
  mul_nonneg (exp_pos _).le (linearMoment_nonneg hC a)

theorem tail_expected (hf : PositiveDensity f) (hg : TwoGaussians f c C a A)
    (hF : EntropyPair F (tensorDensity f)) (hn : 2 ≤ n) (R : ℝ) :
    expectation F (pairAverage (pairTail R)) ≤
      2 * (((∫ X, entropyDensity F (tensorDensity f) X) + n * tailBudget R C a) / (a/2/2)) := by
  obtain ⟨hi,he⟩ := above_budget hf hg hF (R^2/2)
  have ht := (pairAverage_integral (K := pairTail R) (F := F)
    (fun i j _ => tail_integrable hF hg hf R i j)).1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2))
  rw [expectation,expectation,← integral_const_mul]
  refine integral_mono_ae ht (hi.const_mul _) ?_
  filter_upwards [hF.nonneg] with X hx
  rw [mul_left_comm 2]
  exact mul_le_mul_of_nonneg_left (pairTail_average hn R X) hx

theorem error_integrable (hf : PositiveDensity f) (hg : TwoGaussians f c C a A)
    (hF : EntropyPair F (tensorDensity f)) (R B ε : ℝ) (i j : Fin n) :
    Integrable (fun X => F X * tailError R B ε (extract i j X)) := by
  simp_rw [tailError,mul_add (F _),mul_left_comm (F _) B]
  exact (hF.integrable_left.mul_const ε).add ((tail_integrable hF hg hf R i j).const_mul _)

theorem error_average (hn : 2 ≤ n) (R B ε : ℝ) (X : Configuration n) :
    pairAverage (tailError R B ε) X = n * ε / 2 + B * pairAverage (pairTail R) X := by
  have he : pairs (fun _ _ : Fin n => ε) = ε * (((n:ℝ)-1)*n/2) := by
    rw [← pairs_one,pairs_mul]
    simp only [mul_one]
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (n:ℝ)-1 ≠ 0 := by linarith
  unfold pairAverage tailError
  rw [Boltzmann.pairs_add,he,← pairs_mul]
  field_simp

theorem error_expected (hf : PositiveDensity f) (hg : TwoGaussians f c C a A)
    (hF : EntropyPair F (tensorDensity f)) (hn : 2 ≤ n) (R ε : ℝ) (hB : 0 ≤ B) :
    expectation F (pairAverage (tailError R B ε)) ≤
      n * ε / 2 + B * (2 * (((∫ X, entropyDensity F (tensorDensity f) X) +
        n * tailBudget R C a) / (a/2/2))) := by
  have ht := (pairAverage_integral (K := pairTail R) (F := F)
    (fun i j _ => tail_integrable hF hg hf R i j)).1
  simp_rw [expectation,error_average hn,mul_add (F _),mul_left_comm (F _) B]
  rw [integral_add (hF.integrable_left.mul_const _) (ht.const_mul _),integral_mul_const,
    integral_const_mul,hF.mass,one_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (tail_expected hf hg hF hn R) hB)

end Tilt

end Matching

end FengWangKac.Boltzmann
