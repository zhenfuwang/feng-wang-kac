import FengWangKac.BoltzmannTiltClockError
import FengWangKac.BoltzmannAdditiveEnergy

/-! # A tail budget from the entropy relative to the initial product -/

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

def above (r : ℝ) (v : Velocity) := if r ≤ linearEnergy v then linearEnergy v else 0

theorem above_nonneg (r : ℝ) (v : Velocity) : 0 ≤ above r v := by
  unfold above linearEnergy
  split <;> positivity

theorem above_meas (r : ℝ) : Measurable (above r) := by
  have he : Measurable linearEnergy := by unfold linearEnergy; fun_prop
  exact Measurable.ite (measurableSet_le measurable_const he) he measurable_const

theorem tail_exp (h : ExpWeight μ linearEnergy a A) [IsProbabilityMeasure μ] (r : ℝ) :
    Expected μ (fun v => exp (a/2 * above r v)) (1 + exp (-(a*r/2))*A) := by
  have ht : Expected μ (fun v => exp (a*linearEnergy v)) A := ⟨h.finite,h.moment⟩
  refine ((Expected.const μ 1).add (ht.scale (exp_pos (-(a*r/2))).le)).mono
    (measurable_const.mul (above_meas r)).exp (fun _ => (exp_pos _).le) ?_
  intro v
  rw [above]
  split
  · next hh =>
      refine le_add_of_nonneg_of_le zero_le_one ?_
      rw [← exp_add]
      exact exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left hh h.pos.le])
  rw [mul_zero,exp_zero]
  exact le_add_of_nonneg_right (by positivity)

theorem product_gibbs (hf : PositiveDensity f) (hF : EntropyPair F (tensorDensity f))
    (hg : Measurable g) (hp : ∀ v, 0 ≤ g v) (hs : 0 < s)
    (he : Expected (velocityLaw f) (fun v => exp (s * g v)) (1+B)) :
    Integrable (fun X => F X * sampleSum g X) ∧
      expectation F (sampleSum g) ≤ ((∫ X, entropyDensity F (tensorDensity f) X) + n * B) / s := by
  have hi : Integrable (expWeight f g s) := by
    have hu := (velocityLaw_integrable hf).mp he.integrable
    simpa only [expWeight,mul_comm] using hu
  have hm : Measurable (sampleSum (n := n) g) :=
    Finset.measurable_fun_sum _ fun i _ => hg.comp (measurable_pi_apply i)
  have hh := tensorDensity_integrable (N := n) hi
  rw [← tensor_expWeight] at hh
  obtain ⟨hj,ht⟩ := (entropic_of_pair hF).nonnegative_test hs hh hm.aemeasurable
    (ae_of_all _ fun _ => sum_nonneg fun _ _ => hp _)
  have hv : log (∫ v, expWeight f g s v) ≤ B := by
    have hc := he.le
    rw [velocityLaw_integral hf] at hc
    have hz : 0 < ∫ v, expWeight f g s v := by
      apply (integral_pos_iff_support_of_nonneg (fun x => mul_nonneg (hf.pos x).le
        (exp_pos _).le) hi).mpr
      simp [Function.support,(hf.pos _).ne',Real.exp_ne_zero]
    refine (log_le_sub_one_of_pos hz).trans (sub_le_iff_le_add.mpr ?_)
    simpa only [expWeight,mul_comm (f _),add_comm] using hc
  rw [tensor_expWeight,integral_tensorDensity,Real.log_pow] at ht
  exact ⟨hj,ht.trans (div_le_div_of_nonneg_right
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg n))) hs.le)⟩

theorem above_budget (hf : PositiveDensity f) (hg : TwoGaussians f c C a A)
    (hF : EntropyPair F (tensorDensity f)) (r : ℝ) :
    Integrable (fun X => F X * sampleSum (above r) X) ∧
    expectation F (sampleSum (above r)) ≤
      ((∫ X, entropyDensity F (tensorDensity f) X) + n * (exp (-(a/2*r/2))*linearMoment C a)) / (a/2/2) := by
  letI := velocityLaw_prob hf
  exact product_gibbs hf hF (above_meas r) (above_nonneg r) (half_pos (half_pos hg.decay))
    (tail_exp (μ := velocityLaw f) (hg.linear_moment hf) r)

end Tilt

end Matching

end FengWangKac.Boltzmann
