import FengWangKac.BoltzmannLongEntropyTest
import FengWangKac.BoltzmannTwoGaussians

/-! # Symmetric relative entropy and the logarithmic difference -/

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

def contrast (x y : ℝ) := (x-y)*(log x-log y)

def distance (x y : ℝ) := |log x-log y|

theorem contrast_comm (x y : ℝ) : contrast x y = contrast y x := by
  unfold contrast
  ring

theorem distance_comm (x y : ℝ) : distance x y = distance y x := abs_sub_comm _ _

theorem distance_nonneg (x y : ℝ) : 0 ≤ distance x y := abs_nonneg _

theorem contrast_abs (hx : 0 < x) (hy : 0 < y) :
    contrast x y = |x-y| * distance x y := by
  unfold distance contrast
  rcases le_total y x with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h),
      abs_of_nonneg (sub_nonneg.mpr (log_le_log hy h))]
  rw [abs_of_nonpos (sub_nonpos.mpr h),abs_of_nonpos (sub_nonpos.mpr (log_le_log hx h))]
  ring

theorem contrast_nonneg (hx : 0 < x) (hy : 0 < y) : 0 ≤ contrast x y :=
  (contrast_abs hx hy).symm ▸ mul_nonneg (abs_nonneg _) (distance_nonneg _ _)

theorem max_decay (hx : 0 < x) (hy : 0 < y) :
    min x y = max x y * exp (-distance x y) := by
  rcases le_total y x with h|h
  · rw [max_eq_left h,min_eq_right h,distance,abs_of_nonneg (sub_nonneg.mpr (log_le_log hy h)),
      neg_sub,exp_sub,exp_log hx,exp_log hy,mul_div_cancel₀ _ hx.ne']
  rw [max_eq_right h,min_eq_left h,distance_comm,distance,
    abs_of_nonneg (sub_nonneg.mpr (log_le_log hx h)),neg_sub,exp_sub,
    exp_log hx,exp_log hy,mul_div_cancel₀ _ hy.ne']

theorem contrast_eq (hx : 0 < x) (hy : 0 < y) :
    contrast x y = max x y * ((1-exp (-distance x y)) * distance x y) := by
  have he : |x-y| = max x y - min x y := by
    rcases le_total y x with h|h
    · rw [max_eq_left h,min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]
    rw [max_eq_right h,min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h),neg_sub]
  rw [contrast_abs hx hy,he,max_decay hx hy]
  ring

end HardRelaxation

end FengWangKac.Boltzmann
