import FengWangKac.BoltzmannSampleBound

/-! # Comparison of the logarithmic entropy scale with square-root decay -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation.Fluctuation.Restart
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α m r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n} {Z : ∀ n, ℝ → State n}
variable {seq : ℕ → Velocity → ℝ} {ι : Type*} {φ : ℕ → ℕ} {h : Velocity → ℝ}
open Viscosity
variable {P : Scheme b γ f} {times : ℕ → ℝ}
open Appendix
open Sharp.Rosenthal
variable {ξ y z : Velocity} {η κ ρ ν δ₀ U h₀ τ₀ : ℝ} {γ₀ γ₁ : ℝ}
variable {Z₀ : ℝ → ℝ}
variable {p₀ p₁ p₂ j₀ k₀ z₀ z₁ σ₀ h₁ s₀ N : ℝ}
variable {size : ℕ → ℕ} {m₀ j₁ k₁ : ℕ} {J : ℝ → ℝ} {probeSeq : ℕ → ℝ → ℝ}
variable {defect : ℕ → ℕ → ℝ}

theorem sqrt_grows : Tendsto (fun t : ℝ => √t) atTop atTop := by
  simp only [Real.sqrt_eq_rpow]
  exact tendsto_rpow_atTop (by norm_num)

theorem size_root :
    Tendsto (fun n => (logSize n:ℝ) / √(n:ℝ)) atTop (𝓝 0) := by
  have hr : (0:ℝ) < 1/8 := by norm_num
  have ht := (tendsto_rpow_neg_atTop hr).add (isLittleO_log_rpow_atTop hr).tendsto_div_nhds_zero
  have h := ((ht.comp (tendsto_natCast_atTop_atTop (R := ℝ))).pow 4)
  norm_num at h
  have he : Tendsto (fun n : ℕ => (1+log (n:ℝ))^4 / √(n:ℝ)) atTop (𝓝 0) := by
    refine h.congr (fun n => ?_)
    change ((n:ℝ)^(-(1/8:ℝ)) + log n/(n:ℝ)^(1/8:ℝ))^4 = _
    rw [Real.rpow_neg (Nat.cast_nonneg _),← one_div,← add_div,div_pow,
      ← Real.rpow_mul_natCast (Nat.cast_nonneg _),Real.sqrt_eq_rpow]
    norm_num
  have hl := he.add ((sqrt_grows.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).inv_tendsto_atTop)
  rw [add_zero] at hl
  refine squeeze_zero (fun n => by positivity) (fun n => ?_) hl
  change _ ≤ _ / √(n:ℝ) + (√(n:ℝ))⁻¹
  rw [← one_div,← add_div]
  exact div_le_div_of_nonneg_right (Nat.ceil_lt_add_one (by positivity :
    (0:ℝ) ≤ (1 + log (n:ℝ))^4)).le (by positivity)

theorem fast_root (ha : 0 < a) : Fast logSize (fun n => exp (-a * √(n:ℝ))) := by
  intro k _
  have h := (sqrt_grows.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atTop_of_neg
    (neg_lt_zero.mpr (half_pos ha))
  have hu := size_root.const_mul ((k:ℝ) * log 2)
  rw [mul_zero] at hu
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ (tendsto_exp_atBot.comp h)
  filter_upwards [hu.eventually (gt_mem_nhds (half_pos ha)),eventually_gt_atTop 0]
    with n hn hn'
  change _ ≤ exp (-(a/2) * √(n:ℝ))
  have h₂ : exp ((k*logSize n : ℕ) * log 2) = 2^(k*logSize n) := by
    rw [exp_nat_mul,exp_log (by norm_num : (0:ℝ) < 2)]
  rw [← h₂,← exp_add,exp_le_exp]
  rw [← mul_div_assoc] at hn
  have hn₀ := (div_lt_iff₀ (by positivity : 0 < √(n:ℝ))).mp hn
  push_cast
  linarith only [hn₀]

variable {x₀ y₀ : ℕ → ℝ}

theorem Fast.add (hx : Fast size x₀) (hy : Fast size y₀) :
    Fast size (fun n => x₀ n + y₀ n) := by
  intro k hk
  simpa only [mul_add,add_zero] using (hx k hk).add (hy k hk)

theorem Fast.scale (hx : Fast size x₀) (c : ℝ) : Fast size (fun n => c * x₀ n) := by
  intro k hk
  simpa only [mul_left_comm c,mul_zero] using (hx k hk).const_mul c

end Continuation.Fluctuation.Restart
end FengWangKac.Boltzmann
