import FengWangKac.BoltzmannHSUuBalance
import FengWangKac.BoltzmannPairLimitDual

/-! # Bounded dual tests attaining entropy production by monotone exhaustion -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.PairLimit
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P N G Z V σ d₀ p q τ₀ η₀ : ℝ}
variable {t Λ I : ℝ} {X₀ : Spin}
open Viscosity
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
open Fisher Fisher.Temporal
variable {K₀ D₀ : ℝ} {f₀ f₁ g₀ g₁ ψ : Velocity → ℝ} {W : Rate}
variable {z : Event} {H : Event → ℝ} {R₀ : ℕ → Rate}
def signedLog (f : Velocity → ℝ) (x : Event) :=
  log (product f f (before x)) - log (product f f (after x))

theorem signedLog_meas (hf : Measurable f) : Measurable (signedLog f) := by
  have hp : Measurable (product f f) :=
    (hf.comp measurable_fst).mul (hf.comp measurable_snd)
  have ha : Measurable after := by
    rw [show after = before ∘ reversal from funext fun x => (before_reverse x).symm]
    exact measurable_fst.comp reversal.measurable
  exact (hp.comp measurable_fst).log.sub (hp.comp ha).log

theorem signedLog_reverse (f : Velocity → ℝ) (x : Event) :
    signedLog f (reversal x) = -signedLog f x := by
  rw [signedLog,before_reverse,after_reverse,signedLog,neg_sub]

def exactTest (f : Velocity → ℝ) (n : ℕ) (x : Event) :=
  if |signedLog f x| ≤ (n:ℝ) then signedLog f x else 0

theorem exactTest_meas (hf : Measurable f) (n : ℕ) : Measurable (exactTest f n) :=
  Measurable.ite (measurableSet_le (signedLog_meas hf).abs measurable_const)
    (signedLog_meas hf) measurable_const

theorem exactTest_bound (f : Velocity → ℝ) (n : ℕ) (x : Event) : |exactTest f n x| ≤ (n:ℝ) := by
  unfold exactTest
  split
  · assumption
  · simp

theorem exactTest_reverse (f : Velocity → ℝ) (n : ℕ) (x : Event) :
    exactTest f n (reversal x) = -exactTest f n x := by
  simp only [exactTest,signedLog_reverse,abs_neg]
  split <;> simp

def symmetricPayoff (W : Rate) (H : Event → ℝ) (f : Velocity → ℝ) (x : Event) :=
  (1/4:ℝ)*(payoff W.pair H (product f f) x + payoff W.pair H (product f f) (reversal x))

theorem payoff_formula (W : Rate) (H : Event → ℝ) (f : Velocity → ℝ) (x : Event) :
    payoff W.pair H (product f f) x =
      product f f (before x) * H x - product f f (after x) * (exp (H x) - 1) := by
  rw [payoff,← before_reverse]
  rfl

theorem symmetric_exact (W : Rate)
    (hv : 0 < product f f (before z)) (hw : 0 < product f f (after z))
    (hn : |signedLog f z| ≤ (n:ℝ)) :
    symmetricPayoff W (exactTest f n) f z = 1/4 * LongTime.dissipationDensity f z := by
  rw [symmetricPayoff,payoff_formula,payoff_formula,exactTest_reverse,before_reverse,
    after_reverse,exactTest,if_pos hn,signedLog,
    exp_sub,exp_log hv,exp_log hw,neg_sub,exp_sub,exp_log hv,exp_log hw,LongTime.dissipationDensity]
  field_simp
  ring

theorem symmetric_zero (W : Rate) (hn : (n:ℝ) < |signedLog f z|) :
    symmetricPayoff W (exactTest f n) f z = 0 := by
  rw [symmetricPayoff,payoff_formula,payoff_formula,exactTest_reverse,exactTest,if_neg hn.not_ge]
  simp

theorem symmetric_nonneg (W : Rate)
    (hv : 0 < product f f (before z)) (hw : 0 < product f f (after z)) (n : ℕ) :
    0 ≤ symmetricPayoff W (exactTest f n) f z := by
  rcases le_or_gt |signedLog f z| (n:ℝ) with h|h
  · rw [symmetric_exact W hv hw h]
    refine mul_nonneg (by norm_num) ?_
    unfold LongTime.dissipationDensity
    rcases le_total (product f f (before z)) (product f f (after z)) with h'|h'
    · exact mul_nonneg (sub_nonneg.mpr h') (sub_nonneg.mpr (log_le_log hv h'))
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h') (sub_nonpos.mpr (log_le_log hw h'))
  exact (symmetric_zero W h).ge

end FengWangKac.Boltzmann.Continuation.PairLimit
