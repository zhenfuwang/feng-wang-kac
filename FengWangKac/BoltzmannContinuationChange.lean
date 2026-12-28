import FengWangKac.BoltzmannContinuationTest

/-! # Uniform integrable control of the capped polynomial test -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w z : Velocity}
variable {P : Velocity →L[ℝ] Velocity →L[ℝ] ℝ}
variable {ι : Type*} {b : Angular} {β : ℝ → ℝ}
variable {u q : ℝ → Velocity → ℝ} {h : Velocity → ℝ}
variable {x y p : Velocity} {L' C' A' a' c' K' α θ Λ U : ℝ}
variable {seq seq' : ℕ → Velocity → ℝ} {H : ℝ → ℝ} {times : ℕ → ℝ}
variable {n k j : ℕ} {p₀ p₁ p₂ : Pair} {σ : Direction} {W : Rate} {e : Direction}
variable {X Y x₀ x₁ x₂ y₀ y₁ y₂ z₀ z₁ s₀ s₁ m q₀ a₀ b₀ d₀ : ℝ} {x₃ : Spin}
variable {F G : Pair → ℝ} {H₀ : Event → ℝ} {S : Set Velocity} {μ : Measure Velocity}

theorem cap_power (n : ℕ) (j : ℕ) : Measurable (capTest (power n) j) :=
  Measurable.ite (measurableSet_le (power_continuous n).measurable.norm measurable_const)
    (power_continuous n).measurable measurable_const

theorem cap_le (n : ℕ) (j : ℕ) (v : Velocity) : ‖capTest (power n) j v‖ ≤ power n v := by
  unfold capTest
  split_ifs
  · exact (Real.norm_of_nonneg (power_nonneg n _)).le
  rw [norm_zero]
  exact power_nonneg n _

theorem cap_change (n : ℕ) (j : ℕ) (x : Event) :
    ‖collisionChange (capTest (power n) j) x‖ ≤ 4 * pairSize (before x) ^ n := by
  have he : pairSize (after x) = pairSize (before x) := by
    rw [pairSize,pairSize,after,before,energy_outgoing]
  have h (p : Pair) (v : Velocity) (hv : linearEnergy v ≤ pairSize p) :
      ‖capTest (power n) j v‖ ≤ pairSize p^n :=
    (cap_le n _ _).trans ((power_eq n _).trans_le (pow_le_pow_left₀ (linearEnergy_pos _).le hv n))
  have hl (p : Pair) := h p _ (pairSize_left p)
  have hr (p : Pair) := h p _ (pairSize_right p)
  have ha := hl (after x)
  have hb := hr (after x)
  rw [he] at ha hb
  refine (norm_sub_le _ _).trans ?_
  exact le_trans (add_le_add (norm_sub_le _ _) le_rfl)
    (le_trans (add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl)
      (by linarith only [ha,hb,hl (before x),hr (before x)]))

theorem cap_weight (n : ℕ) (hf : PositiveDensity f) (j : ℕ) (x : Event) :
    ‖product f f (before x) * collisionChange (capTest (power n) j) x‖ ≤
      4 * product (Relaxation.weight (2*n) f) (Relaxation.weight (2*n) f) (before x) := by
  rw [norm_mul,Real.norm_of_nonneg (product_pos hf _).le]
  have hp : 0 ≤ pairSize (before x) :=
    (linearEnergy_pos _).le.trans (pairSize_left _)
  have hm := pow_le_pow_left₀ hp (pairSize_mul (before x).1 (before x).2) n
  rw [mul_pow,← power_eq,← power_eq] at hm
  refine (mul_le_mul_of_nonneg_left ((cap_change n j x).trans
    (mul_le_mul_of_nonneg_left hm (by norm_num))) (product_pos hf _).le).trans_eq ?_
  unfold product Relaxation.weight power
  ring

end Continuation

end FengWangKac.Boltzmann
