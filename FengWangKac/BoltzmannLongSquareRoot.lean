import FengWangKac.BoltzmannLongSigned

/-! # Uniform square-root error for comparison at one fixed time -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace LongTime
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}

theorem optimize {x y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) (hd : 0 < δ)
    (h : ∀ r : ℝ, |r| < δ → r * x ≤ y + K*r^2) :
    |x| ≤ ((1 + K*(δ/2)^2)/(δ/2)) * √y := by
  have he (r : ℝ) (hr : r ∈ Ioo 0 δ) : r*|x| ≤ y + K*r^2 := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
      exact h r ((abs_of_pos hr.1).trans_lt hr.2)
    rw [abs_of_nonpos hx,mul_neg,← neg_mul]
    simpa only [neg_sq] using h (-r) (by rw [abs_neg,abs_of_pos hr.1]; exact hr.2)
  rcases hy.1.eq_or_lt with h₀ | h₀
  · subst y
    rw [sqrt_zero,mul_zero]
    have ht : Tendsto (fun r : ℝ => K*r) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds
        (s := Ioi (0:ℝ)) (tendsto_id.const_mul K : Tendsto (fun r : ℝ => K*r) (𝓝 0) _))
    apply ge_of_tendsto ht
    filter_upwards [Ioo_mem_nhdsGT hd] with r hr
    exact le_of_mul_le_mul_left ((he r hr).trans_eq (by ring)) hr.1
  have hz : 0 < √y := sqrt_pos.mpr h₀
  have h₁ : √y ≤ 1 := (sqrt_le_sqrt hy.2).trans_eq sqrt_one
  have ht := he (δ/2*√y) ⟨by positivity,
    (mul_le_of_le_one_right (half_pos hd).le h₁).trans_lt (half_lt_self hd)⟩
  refine le_of_mul_le_mul_left (ht.trans_eq ?_) (by positivity)
  field_simp
  nlinarith only [sq_sqrt h₀.le]

theorem fixed_error (hf : PositiveDensity f) (hg : PositiveDensity g)
    (hc : GaussianDatum f C a) (hd : Floor g d D) :
    ∃ K, 0 < K ∧ ∀ {n : ℕ}, 0 < n → ∀ F : Configuration n → ℝ,
      EntropyPair F (tensorDensity f) → EntropyPair F (tensorDensity g) →
      normalizedEntropy F (tensorDensity f) ≤ 1 →
      |normalizedEntropy F (tensorDensity g) - normalizedEntropy F (tensorDensity f) -
        velocityEntropy f g| ≤ K * √(normalizedEntropy F (tensorDensity f)) := by
  have hr := increment_pos hc.decay hd.exponent
  have hi := (one_sided hf hg hc hd hr.le (small hc.decay hd.exponent).1).1
  obtain ⟨K,hK,h⟩ := quadratic_moment hf hg hr hi
  obtain ⟨δ,hδ,hb⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨(1 + K*(δ/2)^2)/(δ/2),by positivity,?_⟩
  intro n hn F hF hG hu
  apply optimize ⟨hF.entropy_nonneg,hu⟩ hδ
  intro t ht
  obtain ⟨_,hp,he⟩ := hb (y := t) (by rwa [Real.dist_eq,sub_zero])
  linarith only [signed hn hf hg hp hF hG,(abs_le.mp he).2]

end LongTime

end FengWangKac.Boltzmann
