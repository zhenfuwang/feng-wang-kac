import FengWangKac.KacProcessCentered

/-! # A common coefficient bound for the two moment rates -/

noncomputable section
open MeasureTheory Filter Real Set
open scoped ContDiff Topology ENNReal

namespace FengWangKac.KacProcess
open ParticleFisher

variable {N : ℕ} {a : InitialBounds} {W R : RadialWeight N}
variable {f g φ : Configuration N → ℝ} {F G : ℝ → Configuration N → ℝ}
variable {μ ν : Measure (Configuration N)} {t s r c B : ℝ} {A D : Set (Configuration N)}
variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {X Y : ℝ → Ω → Configuration N}
variable {hn : 0 < N} {H : Ω → ℝ} {U : Set Ω}
open KacDiffusion Finset Metric Sharp.Difference
variable {z : Velocity} {V : Configuration N} {δ C K D : ℝ}
  {i j : Fin N} {k : Fin 3} {S : Set (Configuration N)}

def rateEnvelope (φ : Configuration N → ℝ) (K : ℝ) (V : Configuration N) : ℝ :=
  (6 + 12 * K) * (|generator (fun w => φ w ^ 2) V| + |generator φ V|)

theorem linear_bound {u v a b : ℝ} (ha : |a| ≤ C) (hb : |b| ≤ C) :
    a*u - b*v ≤ C * (|u| + |v|) := by
  refine (le_abs_self _).trans ((abs_sub _ _).trans ?_)
  rw [abs_mul,abs_mul,mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right ha (abs_nonneg _))
    (mul_le_mul_of_nonneg_right hb (abs_nonneg _))

theorem square_bound (φ : Configuration N → ℝ) (hc : |c| ≤ K) (V : Configuration N) :
    squareRate φ c V ≤ rateEnvelope φ K V := by
  have hk := (abs_nonneg _).trans hc
  unfold squareRate rateEnvelope
  conv_lhs => rw [← one_mul (generator (fun w => φ w ^ 2) V)]
  apply linear_bound
  · rw [abs_one]
    linarith
  rw [abs_mul,abs_of_pos zero_lt_two]
  linarith

theorem fourth_bound (hv : |φ V| ≤ K) (hc : |c| ≤ K) :
    fourthRate φ c V ≤ (φ V - c) ^ 2 * rateEnvelope φ K V := by
  have hk := (abs_nonneg _).trans hc
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply linear_bound
  · norm_num
    linarith
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 8),abs_of_pos (by norm_num : (0:ℝ) < 4)]
  linarith

end FengWangKac.KacProcess
