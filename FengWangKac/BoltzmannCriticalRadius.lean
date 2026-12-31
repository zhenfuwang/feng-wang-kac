import FengWangKac.BoltzmannCriticalLoss

/-! # Balancing the velocity weight with the angular deficit -/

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
namespace Critical

def order (γ : ℝ) := 9 / (3 + γ)

theorem order_pos (hγ : VerySoft γ) : 0 < order γ :=
  div_pos (by norm_num) (by linarith [hγ.1])

def radius (γ ρ d M X : ℝ) := d / (M ^ (ρ/3) * X ^ (3 / (3 + γ)))

theorem radius_pos (hd : 0 < d) (hM : 0 < M) (hX : 0 < X) (γ ρ : ℝ) :
    0 < radius γ ρ d M X := by unfold radius; positivity

theorem cube (hM : 0 < M) (hX : 0 < X) (γ ρ d : ℝ) :
    2^order γ / (M^ρ * X^order γ) * (d^3 / 2^order γ) = radius γ ρ d M X ^ 3 := by
  rw [radius,div_pow,mul_pow,← Real.rpow_natCast (M^(ρ/3)),← Real.rpow_mul hM.le,
    ← Real.rpow_natCast (X^(3/(3+γ))),← Real.rpow_mul hX.le]
  push_cast
  rw [show ρ/3*3 = ρ by ring,show 3/(3+γ)*3 = order γ by unfold order; ring]
  field_simp

theorem Balance.radius_eq (h : Balance γ ν₀ ρ) (hd : 0 < d) (hM : 0 < M) (hX : 0 < X) :
    M * radius γ ρ d M X ^ γ * radius γ ρ d M X ^ 3 =
      d^(3+γ) * (M^(ρ/3))^ν₀ / X^3 := by
  have hr := radius_pos hd hM hX γ ρ
  have hp : 0 < 3 + γ := by linarith [h.soft.1]
  have he : M = (M^(ρ/3))^ν₀ * (M^(ρ/3))^(3+γ) := by
    rw [← Real.rpow_add (by positivity),← Real.rpow_mul hM.le,
      show ρ/3 * (ν₀ + (3 + γ)) = 1 by linarith only [h.scale],Real.rpow_one]
  rw [mul_assoc,← Real.rpow_natCast (radius γ ρ d M X),← Real.rpow_add hr]
  push_cast
  rw [add_comm γ,radius,Real.div_rpow hd.le (by positivity),
    Real.mul_rpow (by positivity) (by positivity),← Real.rpow_mul hX.le,
    div_mul_cancel₀ _ hp.ne',Real.rpow_ofNat]
  nth_rw 1 [he]
  field_simp

theorem Balance.compress (h : Balance γ ν₀ ρ) (hd : 0 < d) (hM : 0 < M) (hX : 0 < X)
    (K L : ℝ) :
    1 + 8*L/X^3 * (∫ z, localPower γ z) +
      M*radius γ ρ d M X^γ * (radius γ ρ d M X^3 * K +
        2^order γ / (M^ρ * X^order γ) * (d^3 / 2^order γ)) =
      1 + (8*L*(∫ z, localPower γ z) + d^(3+γ) * (K+1) * (M^(ρ/3))^ν₀) / X^3 := by
  rw [cube hM hX,← mul_add_one,← mul_assoc (M*_ : ℝ),h.radius_eq hd hM hX]
  ring

end Critical
end Continuation
end FengWangKac.Boltzmann
