import FengWangKac.BoltzmannLongKernel

/-! # First differences of the density product and of a test with bounded curvature -/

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

def signedChange (f ψ : Velocity → ℝ) (x : Event) :=
  (product f f (after x) - product f f (before x)) * collisionChange ψ x

theorem upper_log_gap (ha : 0 < a) (hb : 0 < d) (hk : a ≤ K) :
    a-d ≤ K * |log a - log d| := by
  have he := Real.log_le_sub_one_of_pos (div_pos hb ha)
  rw [Real.log_div hb.ne' ha.ne',le_sub_iff_add_le,le_div_iff₀ ha] at he
  exact le_trans (show a-d ≤ a*(log a-log d) by linarith)
    ((mul_le_mul_of_nonneg_left (le_abs_self _) ha.le).trans
      (mul_le_mul_of_nonneg_right hk (abs_nonneg _)))

theorem density_gap (hf : LogSlice f c C a A L) (p : Pair) (σ : Direction) :
    |product f f (after (p,σ)) - product f f (before (p,σ))| ≤
      C^2 * pairBell a p * |logIncrement f p σ| := by
  have hx := product_pos hf.density (after (p,σ))
  have hy := product_pos hf.density (before (p,σ))
  rw [logIncrement,gainRatio,Real.log_div hx.ne' hy.ne']
  apply abs_le.mpr
  constructor
  · rw [neg_le,neg_sub,abs_sub_comm (log _)]
    exact upper_log_gap hy hx (hf.bounds.pair_upper p)
  exact upper_log_gap hx hy (hf.bounds.outgoing_upper (p,σ))

theorem change_bound (hd : ContDiff ℝ 2 ψ) (hB : Curvature ψ B) (p : Pair) (σ : Direction) :
    |collisionChange ψ (p,σ)| ≤ 3*B*speed p*‖shift p σ‖ := by
  have he : collisionChange ψ (p,σ) = weakFlux ψ p σ := by
    simp only [collisionChange,weakFlux,before,after,pairSum,sub_add_eq_sub_sub]
  rw [he]
  have hl := ((fderiv ℝ ψ p.1 - fderiv ℝ ψ p.2).le_opNorm (shift p σ)).trans
    (mul_le_mul_of_nonneg_right (hB.first hd p.1 p.2) (norm_nonneg _))
  rw [Real.norm_eq_abs] at hl
  have hu : B*‖shift p σ‖^2 ≤ B*speed p*‖shift p σ‖ := by
    rw [sq,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (shift_le_speed p σ) hB.nonneg) (norm_nonneg _)
  change |_| ≤ B*speed p*‖shift p σ‖ at hl
  have hj := abs_le.mp (hB.weakFlux hd p σ)
  exact abs_le.mpr ⟨by linarith [(abs_le.mp hl).1],by linarith [(abs_le.mp hl).2]⟩

end LongTime

end FengWangKac.Boltzmann
