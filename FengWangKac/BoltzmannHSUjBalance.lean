import FengWangKac.BoltzmannHSUjBand

/-! # Choosing a moment order and balancing the peak-height powers -/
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
variable {t ρ η κ μ₀ χ ζ τ₀ θ₀ θ₁ a₁ δ₀ δ₁ e₀ e₁ : ℝ}
namespace Late
open Critical
variable {γ₀ γ₁ γ₂ : ℝ}

theorem choose_index (hα : 0 < α) (hν : 0 < ν₀) :
    ∃ j : ℕ, 2 ≤ α*j ∧ 4 ≤ j*ν₀ := by
  obtain ⟨j,hj⟩ := exists_nat_gt (max (2/α) (4/ν₀))
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hj
  exact ⟨j,by rw [mul_comm]; exact ((div_lt_iff₀ hα).mp h₁).le,((div_lt_iff₀ hν).mp h₂).le⟩

theorem fast_scale (hM : 1 ≤ M) (ha : M^α ≤ X) (hj : 2 ≤ α*j) :
    M^2 ≤ X^j := by
  rw [← Real.rpow_two]
  exact (Real.rpow_le_rpow_of_exponent_le hM hj).trans
    ((Real.rpow_mul_natCast (zero_le_one.trans hM) _ _).trans_le
      (pow_le_pow_left₀ (Real.rpow_nonneg (zero_le_one.trans hM) _) ha j))

theorem fast_force (hM : 1 ≤ M) (hX : 1 ≤ X) (hj : 4 ≤ j*ν₀)
    (hc : 0 < c) (hd : 0 < d) (hp : r/(c*d) ≤ X) :
    r*(M*M^ν₀) ≤ (c*(M*X^j)^ν₀) * (d*M/X^3) := by
  have hM' := zero_lt_one.trans_le hM
  have hX' := zero_lt_one.trans_le hX
  have hi : X^4 ≤ (X^j)^ν₀ := by
    rw [← Real.rpow_natCast_mul hX'.le,← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hX (by push_cast; exact hj)
  rw [Real.mul_rpow hM'.le (by positivity)]
  calc
    _ ≤ X*(c*d)*(M*M^ν₀) := mul_le_mul_of_nonneg_right
      ((div_le_iff₀ (by positivity)).mp hp) (by positivity)
    _ = c*(M^ν₀*X^4)*(d*M/X^3) := by field_simp
    _ ≤ _ := by gcongr

theorem fast_balance (hM : 1 ≤ M) (hX : 1 ≤ X) (hν : 0 < ν₀)
    (hj : 4 ≤ j*ν₀) (hc : 0 < c) (hd : 0 < d) (hB : 0 < B)
    (hp : (4*A*B+2)/(c*d) ≤ X) (hl : L ≤ M^ν₀ * A)
    (hq : 2*x₀ ≤ 4*(M*L)*B - (c*(M*X^j)^ν₀)*(d*M/X^3)) :
    x₀ ≤ -(M^(1+3*ν₀/4)) := by
  have hi := fast_force hM hX hj hc hd hp
  have hM' := zero_lt_one.trans_le hM
  have he : M^(1+3*ν₀/4) ≤ M*M^ν₀ := by
    rw [Real.rpow_add hM',Real.rpow_one]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hM (by linarith)) hM'.le
  linarith only [he,hi,hq,mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ M*B)]

end Late
end Continuation
end FengWangKac.Boltzmann
