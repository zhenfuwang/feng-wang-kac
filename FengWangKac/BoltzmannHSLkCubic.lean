import FengWangKac.BoltzmannHSLkBarrier

/-! # All-time moment control from energy and a uniform cubic bound -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Uniform
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ}


private theorem choose_small (x : ℝ) : ∃ η > (0 : ℝ), 2 * η * x ≤ 1 / 200 := by
  have hh : 0 < 1 + |x| := by positivity
  refine ⟨1 / (400 * (1 + |x|)), by positivity, ?_⟩
  field_simp
  linarith only [le_abs_self x]

theorem moment_le (hf : LogSlice f c C a A L) (hN : 0 < N) (hle : n ≤ N) :
    moment n f ≤ moment N f :=
  integral_mono_of_nonneg (ae_of_all _ (weight_nonneg hf.density n))
    (weight_int hf hN) (ae_of_all _ fun v => mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (bracket_ge_one v) hle) (hf.density.pos v).le)

/-- The increment of an arbitrarily high moment has a finite bound independent
of the time horizon, the rate of angular collisions, and the kinetic exponent
within any compact subinterval. Only the initial energy and the cubic bound
are needed for the increment. -/
theorem from_cubic (h₀ : VerySoft γ₀) (n : ℕ) (B M : ℝ) :
    ∃ K > (0 : ℝ), ∀ ⦃b : Angular⦄ ⦃γ τ c C a A L : ℝ⦄ ⦃u : ℝ → Velocity → ℝ⦄,
      b.Folded → γ ∈ Icc γ₀ (-2) → LogSolution b γ u τ c C a A L →
      moment 2 (u 0) ≤ M →
      (∀ t ∈ Icc 0 τ, Expected volume (fun v => u t v ^ 3) B) →
      ∀ t ∈ Icc 0 τ, moment (2 * (n + 6)) (u t) ≤ moment (2 * (n + 6)) (u 0) + K := by
  obtain ⟨α,hα,hα'⟩ := exists_between h₀.1
  have ha : VerySoft α := ⟨hα,hα'.le.trans h₀.2⟩
  obtain ⟨η,hη,hsmall⟩ := choose_small (M + radialCost α B)
  obtain ⟨K,hK,hq⟩ := split_power hα' h₀.2 hη (mul_pos zero_lt_two (bound_pos n))
  let R := residual n (K + 1) η * M
  refine ⟨1 + |400 * R|, by positivity, ?_⟩
  intro b γ τ c C a A L u hb hγ hu hM hB t ht
  have hγ' : VerySoft γ := ⟨h₀.1.trans_le hγ.1, hγ.2⟩
  have hR : 0 ≤ R := mul_nonneg (residual_pos (by linarith : 0 < K + 1) hη n).le
    ((moment_nonneg hu.initial.density 2).trans hM)
  refine le_trans ?_ (add_le_add_left ((le_abs_self (400 * R)).trans
    (le_add_of_nonneg_left zero_le_one)) _)
  refine barrier hu hb hγ' ht hR ?_
  intro r hr
  have hr' : r ∈ Icc 0 τ := ⟨hr.1.le, hr.2.le.trans ht.2⟩
  have hf := hu.slice _ hr'
  have he := energy_conserved hf hu.initial (LongTime.moments hu hb hγ' hr')
  exact response_bound hf hb hγ' (remaining_nonneg (clockRate_pos b).le hr.2.le)
    ha (hB _ hr') (he.trans_le hM) hη hK hsmall (hq γ hγ)

theorem cubic_cap {I : ℝ} (hI : Fisher.information f ≤ I) :
    Fisher.cubicCap f ≤ sobolevFactor ^ 6 * (I / 4) ^ 3 := by
  unfold Fisher.cubicCap
  unfold Fisher.information at hI
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (integral_nonneg (fun _ => sq_nonneg _)) (by linarith only [hI]) 3)
    (by positivity)

end Continuation.Uniform
end FengWangKac.Boltzmann
