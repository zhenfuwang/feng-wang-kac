import FengWangKac.BoltzmannHSEoCost

/-! # The net damping dominates the inner-scale frequency -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Partial
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P Q N G Z V σ d₀ p q τ₀ η₀ : ℝ}
open Fisher.LocalCap

variable {j : ℝ}

theorem negligible (h : s < t) (K : ℝ) (hP : 0 < P) :
    ∀ᶠ M : ℝ in atTop, K * M^s ≤ P * M^t := by
  have hh := (tendsto_rpow_atTop (sub_pos.mpr h)).eventually (eventually_ge_atTop (K/P))
  filter_upwards [hh,eventually_gt_atTop (0:ℝ)] with M hM hm
  rw [Real.rpow_sub hm,div_le_div_iff₀ hP (by positivity)] at hM
  exact hM.trans_eq (mul_comm _ _)

theorem threshold (H : Scales γ₀ ν₀ σ k p q j α) (hP : 0 < P) (K : ℝ) :
    ∀ᶠ M : ℝ in atTop, 2*M^(-k) ≤ π/2 ∧
      ∀ X > (0:ℝ), X ≤ M^α →
        K * M^(1-j*(γ₀+3)) + 2*M^q ≤ P * (M^(ν₀*k) / X^3) := by
  have hl : 0 < P/2 := by positivity
  have h₁ := negligible H.inner K hl
  have h₂ := negligible H.negative 2 hl
  have h₃ := (tendsto_rpow_neg_atTop H.law.exponent).const_mul (2:ℝ)
  rw [mul_zero] at h₃
  filter_upwards [h₁,h₂,h₃.eventually (ge_mem_nhds (by positivity : (0:ℝ) < π/2)),
    eventually_gt_atTop (0:ℝ)] with M hi hq hm hp
  refine ⟨hm,fun X hX hx => ?_⟩
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  have ha (s : ℝ) : M^s * X^3 ≤ M^(s+3*α) := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hX.le hx 3)
      (show 0 ≤ M^s by positivity)).trans_eq ?_
    rw [← Real.rpow_mul_natCast hp.le,← Real.rpow_add hp]
    push_cast
    rw [mul_comm α]
  have hK : 0 ≤ K ∨ K ≤ 0 := le_total _ _
  rcases hK with hh|hh
  · linarith only [mul_le_mul_of_nonneg_left (ha (1-j*(γ₀+3))) hh,hi,ha q,hq]
  linarith only [mul_nonpos_of_nonpos_of_nonneg hh
    (show 0 ≤ M^(1-j*(γ₀+3))*X^3 by positivity),ha q,hq,
    show 0 ≤ P*M^(ν₀*k) by positivity]


end FengWangKac.Boltzmann.Continuation.Partial
