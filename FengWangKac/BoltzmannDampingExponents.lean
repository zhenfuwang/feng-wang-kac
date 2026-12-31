import FengWangKac.BoltzmannStabilityKernel
import FengWangKac.BoltzmannContinuationLoss

/-! # Transferring the kinetic weight at a cost of one polynomial moment -/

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
namespace Damping

variable {γ₀ γ₁ γ₂ : ℝ}

/-- A small exponent margin lets a polynomial moment pay for the
velocity weight without multiplying the integrable singularity by it. -/
structure Split (γ₀ γ₁ : ℝ) (n : ℕ) (α : ℝ) : Prop where
  exponent : VerySoft γ₁
  gap : γ₁ = γ₀ - 3*α
  positive : 0 < α
  degree : 3 ≤ n
  power : 3 ≤ α*((n:ℝ)-3)

theorem split_exists (hγ₀ : VerySoft γ₀) : ∃ γ₁ n α, Split γ₀ γ₁ n α := by
  let a := (γ₀ + 3)/6
  have ha : 0 < a := by unfold a; linarith [hγ₀.1]
  obtain ⟨n,hn⟩ := exists_nat_gt (3/a + 3)
  have h₃ : (3:ℝ) ≤ n := by
    have : 0 < 3/a := by positivity
    linarith
  exact ⟨γ₀-3*a,n,a,⟨by unfold a; linarith [hγ₀.1],by linarith [hγ₀.2]⟩,
    rfl,ha,by exact_mod_cast h₃,(div_le_iff₀' ha).mp (by linarith)⟩

theorem Split.local_bound (h : Split γ₀ γ₁ n α) (hγ : VerySoft γ)
    (he : γ₀ ≤ γ) (hX : 1 ≤ X) (hr : 0 ≤ r) (hr' : r < 1) :
    X^3*r^γ ≤ X^n + r^γ₁ := by
  have h₀ := zero_lt_one.trans_le hX
  rcases hr.eq_or_lt with hz|hz
  · rw [← hz,Real.zero_rpow (show γ ≠ 0 by linarith [hγ.2]),mul_zero]
    exact add_nonneg (by positivity) (Real.rpow_nonneg (by norm_num) _)
  rcases le_total X (r^(-α)) with hx|hx
  · apply le_add_of_nonneg_of_le (by positivity)
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h₀.le hx 3)
      (Real.rpow_nonneg hz.le γ)).trans ?_
    rw [← Real.rpow_natCast _ 3,← Real.rpow_mul hz.le,← Real.rpow_add hz]
    apply Real.rpow_le_rpow_of_exponent_ge hz hr'.le
    rw [h.gap]
    push_cast
    linarith only [he]
  apply le_add_of_le_of_nonneg _ (by positivity)
  have hn : 0 ≤ (n:ℝ)-3 := sub_nonneg.mpr (by exact_mod_cast h.degree)
  have hi := Real.rpow_le_rpow (Real.rpow_nonneg hz.le _) hx hn
  rw [← Real.rpow_mul hz.le] at hi
  have hj := (Real.rpow_le_rpow_of_exponent_ge hz hr'.le
    (show -α*((n:ℝ)-3) ≤ γ by linarith only [h.power,hγ.1])).trans hi
  refine (mul_le_mul_of_nonneg_left hj (pow_nonneg h₀.le 3)).trans_eq ?_
  rw [← Real.rpow_natCast _ 3,← Real.rpow_add h₀]
  push_cast
  rw [add_sub_cancel,Real.rpow_natCast]

end Damping
end Continuation
end FengWangKac.Boltzmann
