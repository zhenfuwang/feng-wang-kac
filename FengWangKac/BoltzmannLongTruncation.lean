import FengWangKac.BoltzmannLongMoments

/-! # A one-sided continuity estimate for the Boltzmann entropy under an L³ bound -/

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

theorem multiplication {x y z : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) :
    2*δ*(x*z) ≤ x + δ^2*(y*z^2) := by
  linarith only [mul_nonneg hx (sq_nonneg (1-δ*z)),
    mul_nonneg (sq_nonneg δ) (sub_nonneg.mpr (mul_le_mul_of_nonneg_right hy (sq_nonneg z)))]

theorem entropy_scalar {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hδ : 0 ≤ δ) :
    2*δ*(log x*x - log y*y) ≤ |x-y| + δ^2*(2*(x+x^3) + (log y)^2*y) := by
  rcases le_total y x with h | h
  · have hl : log x*x - log y*y ≤ (x-y)*(1+x) := by
      have he := mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos (div_pos hx hy)) hy.le
      rw [log_div hx.ne' hy.ne',sub_mul (x/y),div_mul_cancel₀ _ hy.ne'] at he
      have hu : log x ≤ x := (log_le_sub_one_of_pos hx).trans (sub_le_self _ zero_le_one)
      linarith only [he,mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr h)]
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    refine (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 2*δ)).trans
      ((multiplication (sub_nonneg.mpr h) (sub_le_self x hy.le)).trans ?_)
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    linarith only [mul_nonneg hx.le (sq_nonneg (1-x)),mul_nonneg (sq_nonneg (log y)) hy.le]
  have hl : log x*x - log y*y ≤ (y-x)*(-log y) := by
    linarith only [mul_le_mul_of_nonneg_right (log_le_log hx h) hx.le]
  rw [abs_of_nonpos (sub_nonpos.mpr h),neg_sub]
  refine (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 2*δ)).trans
    ((multiplication (sub_nonneg.mpr h) (sub_le_self y hx.le)).trans ?_)
  rw [neg_sq,mul_comm y]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (by positivity)) (sq_nonneg _))

theorem entropy_difference (hf : PositiveDensity f) (hg : PositiveDensity g)
    (hb : TwoGaussians f c C a A) (hu : TwoGaussians g d M l D)
    (he : (∫ v, log (g v) * f v) = ∫ v, log (g v) * g v) :
    velocityEntropy f g = ∫ v, log (f v)*f v - log (g v)*g v := by
  rw [integral_sub (log_cross hf hb hf hb) (log_cross hg hu hg hu),← he,
    ← integral_sub (log_cross hf hb hf hb) (log_cross hf hb hg hu)]
  apply integral_congr_ae
  filter_upwards with v
  rw [log_div (hf.pos v).ne' (hg.pos v).ne']
  ring

end LongTime

end FengWangKac.Boltzmann
