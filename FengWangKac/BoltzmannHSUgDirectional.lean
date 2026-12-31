import FengWangKac.BoltzmannHSUgEquation

/-! # Directional limits from mixed second differences -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Appendix.ClassicalUpgrade.HigherOrder.Spacetime
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {v w x y z ξ η ξ' η' : Velocity} {f g : Velocity → ℝ}
variable {u : ℝ → Velocity → ℝ} {H J : ℝ → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ} {b : Angular} {X : Spin}
variable {p q p' q' : ℝ}

variable {h α μ σ : ℝ}

open Decay
open Third
variable {n k j i : ℕ} {d : ℕ} {X₀ : Frame} {u₀ : Velocity}
variable {xs ys zs : List Velocity}

variable {u' w₁ w₂ : ℝ → Velocity → ℝ} {f₁ f₂ g₁ g₂ : Velocity → ℝ}
variable {L₁ L₂ M₁ M₂ : ℝ} {I : Set ℝ}
def ratio (n : ℕ) := (1/2:ℝ)^n

theorem ratio_mem (n : ℕ) : ratio n ∈ Ioc (0:ℝ) 1 :=
  ⟨by unfold ratio; positivity,pow_le_one₀ (by norm_num) (by norm_num)⟩

theorem ratio_tendsto : Tendsto ratio atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

theorem eventually_step (x : Velocity) : ∀ᶠ n in atTop, ratio n * ‖x‖ ≤ 1 := by
  have hi := ratio_tendsto.mul_const ‖x‖
  rw [zero_mul] at hi
  exact hi.eventually (ge_mem_nhds zero_lt_one)

theorem short (hp : 0 < p) (hx : p*‖x‖ ≤ 1) : ‖p • x‖ ≤ 1 := by
  rw [norm_smul,Real.norm_of_nonneg hp.le]
  exact hx

theorem Shape.small (hf : Shape k 2 M f) (hp : 0 < p) (hx : p*‖x‖ ≤ 1)
    (hy : p*‖y‖ ≤ 1) (v : Velocity) :
    |inc (p • y) (inc (p • x) f) v / p| ≤ M*‖x‖*‖y‖*p := by
  rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
  have hi := ((hf.step (short hp hx)).step (short hp hy)).size.bound v
  rw [norm_smul,norm_smul,Real.norm_of_nonneg hp.le] at hi
  exact hi.trans_eq (by ring)

theorem Shape.halve (hf : Shape k 2 M f) (hp : 0 < p) (hx : p*‖x‖ ≤ 1) (v : Velocity) :
    |diff x p f v - diff x (p/2) f v| ≤ M * ‖x‖^2 * p := by
  have ha : (p/2)*‖x‖ ≤ 1 := by linarith
  have hi := hf.small (half_pos hp) ha ha v
  have hm := hf.nonneg
  rw [step_algebra,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  rw [abs_div,abs_of_pos (half_pos hp),div_le_iff₀ (half_pos hp)] at hi
  linarith only [hi,show 0 ≤ M * ‖x‖^2 * p^2 by positivity]

theorem Shape.limit (hf : Shape k 2 M f) (v x : Velocity) :
    ∃ a, Tendsto (fun n => diff x (ratio n) f v) atTop (𝓝 a) := by
  apply cauchySeq_tendsto_of_complete
  apply cauchySeq_of_summable_dist
  refine Summable.of_norm_bounded_eventually
    ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left
      (M * ‖x‖^2)) ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_step x] with n hn
  rw [Real.norm_of_nonneg dist_nonneg,Real.dist_eq,show ratio n.succ = ratio n/2 by
    unfold ratio; rw [pow_succ]; ring]
  exact hf.halve (ratio_mem n).1 hn v

end Appendix.ClassicalUpgrade.HigherOrder.Spacetime
end FengWangKac.Boltzmann
