import FengWangKac.BoltzmannHSUyRecoil

/-! # Matching the singular convolution scale with the weighted peak -/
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

theorem high_cube (hf : PositiveDensity f) : high 12 3 0 f = velocityCube f := by
  funext v
  have hz : v ∈ {w : Velocity | (0:ℝ) ≤ bracket w ^ 3 * f w} :=
    mul_nonneg (pow_nonneg (bracket_pos _).le _) (hf.pos v).le
  rw [high,indicator_of_mem hz,weighted,velocityCube]
  norm_cast

theorem inverse_match (hc : γ+ν₀ = -2) (hM : 0 < M) (hX : 0 < X) :
    M * ((M * X^4)⁻¹)^γ * (((M * X^4)⁻¹)^3) = (M * X^4)^ν₀ / X^4 := by
  have hp : 0 < M * X^4 := by positivity
  rw [mul_assoc,← Real.rpow_natCast _ 3,← Real.rpow_add (by positivity),
    show γ + ((3:ℕ):ℝ) = -(ν₀-1) by push_cast; linarith only [hc],
    Real.inv_rpow hp.le,Real.rpow_neg hp.le,inv_inv,Real.rpow_sub hp,Real.rpow_one]
  field_simp

theorem loss_match (hc : γ+ν₀ = -2) (hM : 0 < M) (hX : 0 < X) (K B : ℝ) :
    M * ((M * X^4)⁻¹)^γ * ((((M * X^4)⁻¹)^3) * K +
      2^(12:ℝ)/(M^(3:ℝ) * X^(12:ℝ))*B) =
      (M * X^4)^ν₀ / X^4 * (K + 2^12*B) := by
  rw [← inverse_match hc hM hX,mul_assoc _ (((M * X^4)⁻¹)^3) (K + _)]
  congr 1
  norm_cast
  field_simp

theorem convolution_match (hγ : VerySoft γ) (hν : 0 < ν₀) (hc : γ+ν₀ = -2)
    (hf : PositiveDensity f) (hm : Continuous f) (hp : ∀ w, f w ≤ f v)
    (hB : Expected volume (velocityCube f) B) :
    Continuation.loss γ f v ≤ 1 +
      (f v * bracket v^4)^ν₀ / bracket v^4 * ((∫ z, kernel γ 3 z) + 2^12*B) := by
  have h : Balance γ ν₀ 3 := ⟨hγ,hν,by norm_num,by linarith only [hc]⟩
  have hM := hf.pos v
  have hX := bracket_pos v
  have hh : Expected volume (high 12 3 0 f) B := by rwa [high_cube hf]
  have he := h.loss (show 0 < (f v * bracket v^4)⁻¹ by positivity)
    (by norm_num) (by norm_num) hf hm hp hh v
  rw [loss_match hc hM hX,mul_zero,zero_div,zero_mul,add_zero] at he
  exact he

end Critical
end Continuation
end FengWangKac.Boltzmann
