import FengWangKac.BoltzmannCompactChaosMoment

/-! # Exponential integrability of the log likelihood at an unbounded reference slice -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation.CompactChaos
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α m r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n} {Z : ∀ n, ℝ → State n}
variable {seq : ℕ → Velocity → ℝ} {ι : Type*} {φ : ℕ → ℕ} {h : Velocity → ℝ}
open Viscosity Partial Partial.Smoothing
variable {P : Scheme b γ f} {times : ℕ → ℝ}
open Terminal Appendix

theorem tilt_bound (hf : PositiveDensity f) (hg : PositiveDensity g)
    (hd : Floor g d D) (hr : r ∈ Ioc (0:ℝ) 1) (ha : 2*r*D ≤ a) (v : Velocity) :
    renyiIntegrand r f g v ≤ exp (-r*log d) * (exp (a*‖v‖^2)*f v + (f v)^3) := by
  have hp := hf.pos v
  have hq := hg.pos v
  have h₀ := hd.amplitude
  have hl := log_le_log (mul_pos h₀ (exp_pos _)) (hd.lower v)
  rw [log_mul h₀.ne' (exp_pos _).ne',log_exp] at hl
  have h₁ : r*log (f v/g v) ≤ -r*log d + r*(log (f v)+D*‖v‖^2) := by
    rw [log_div hp.ne' hq.ne']
    linarith only [mul_le_mul_of_nonneg_left hl hr.1.le]
  have h₂ : exp (r*(log (f v)+D*‖v‖^2)) ≤ exp (a*‖v‖^2) + (f v)^2 := by
    rcases le_total (log (f v)) (D*‖v‖^2) with h|h
    · refine le_add_of_le_of_nonneg (exp_le_exp.mpr ?_) (sq_nonneg _)
      linarith only [mul_le_mul_of_nonneg_left h hr.1.le,
        mul_le_mul_of_nonneg_right ha (sq_nonneg ‖v‖)]
    have h₃ : 0 ≤ log (f v) := (mul_nonneg hd.exponent.le (sq_nonneg _)).trans h
    refine le_add_of_nonneg_of_le (exp_pos _).le (le_trans (exp_le_exp.mpr ?_)
      (show exp (log (f v)+log (f v)) ≤ (f v)^2 by rw [exp_add,exp_log hp,sq]))
    linarith only [mul_le_mul_of_nonneg_left h hr.1.le,
      mul_le_mul_of_nonneg_right hr.2 h₃]
  refine (mul_le_mul_of_nonneg_left (exp_le_exp.mpr h₁) hp.le).trans ?_
  rw [exp_add]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₂ (exp_pos _).le)
    hp.le).trans_eq (by ring)

theorem tilt (hf : PositiveDensity f) (hg : PositiveDensity g)
    (hd : Floor g d D) (ha : 0 < a) (hm : Integrable (fun v => exp (a*‖v‖^2)*f v))
    (hc : Integrable (fun v => (f v)^3)) :
    ∃ r > (0:ℝ), Integrable (renyiIntegrand r f g) := by
  let r := LongTime.increment a D
  have hr : 0 < r := increment_pos ha hd.exponent
  have he : 2*r*D ≤ a := (LongTime.small ha hd.exponent).2.trans (half_le_self ha.le)
  refine ⟨r,hr,((hm.add'' hc).const_mul (exp (-r*log d))).mono' ?_ ?_⟩
  · exact (hf.integrable.aemeasurable.mul
      (((hf.integrable.aemeasurable.div hg.integrable.aemeasurable).log).const_mul r).exp
      ).aestronglyMeasurable
  exact ae_of_all _ (fun v =>
    (Real.norm_of_nonneg (mul_pos (hf.pos v) (exp_pos _)).le).trans_le
      (tilt_bound hf hg hd ⟨hr,min_le_left _ _⟩ he v))

theorem from_moment (hf : PositiveDensity f) (hg : PositiveDensity g)
    (hd : Floor g d D) (ha : 0 < a) (hm : Integrable (fun v => exp (a*‖v‖^2)*f v))
    (hc : Integrable (fun v => (f v)^3)) :
    ∃ K, 0 < K ∧ ∀ {n : ℕ}, 0 < n → ∀ F : Configuration n → ℝ,
      EntropyPair F (tensorDensity f) → EntropyPair F (tensorDensity g) →
      normalizedEntropy F (tensorDensity f) ≤ 1 →
      |normalizedEntropy F (tensorDensity g) - normalizedEntropy F (tensorDensity f) -
        velocityEntropy f g| ≤ K * √(normalizedEntropy F (tensorDensity f)) := by
  obtain ⟨r,hr,hi⟩ := tilt hf hg hd ha hm hc
  obtain ⟨K,hK,h⟩ := quadratic_moment hf hg hr hi
  obtain ⟨δ,hδ,hb⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨(1 + K*(δ/2)^2)/(δ/2),by positivity,?_⟩
  intro n hn F hF hG hu
  apply optimize ⟨hF.entropy_nonneg,hu⟩ hδ
  intro t ht
  obtain ⟨_,hp,he⟩ := hb (y := t) (by rwa [Real.dist_eq,sub_zero])
  linarith only [signed hn hf hg hp hF hG,(abs_le.mp he).2]

end Continuation.CompactChaos
end FengWangKac.Boltzmann
