import FengWangKac.BoltzmannHSUyBand
import FengWangKac.BoltzmannHSUyLoss

/-! # Critical absorption at high velocities -/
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

theorem absorb_weighted_peak {J : ℝ}
    (hM : 0 < M) (hX : 0 < X) (hβ : 0 ≤ B) (hD : 0 < D) (hA : 0 < A)
    (hX' : 4*B*K/(A*D) ≤ X) (hl : L ≤ 1 + (M*X^4)^ν₀ / X^4 * K)
    (hj : 2*J ≤ 4*(M*L)*B - (A*(M*X^4)^ν₀) * (D*M/X^3)) : J ≤ 2*B*M := by
  have hh : 4*B*K ≤ X*(A*D) := (div_le_iff₀ (by positivity)).mp hX'
  have h : 4*B*M*((M*X^4)^ν₀ / X^4 * K) ≤ (A*(M*X^4)^ν₀) * (D*M/X^3) := by
    calc
      _ = 4*B*K * (M * (M*X^4)^ν₀ / X^4) := by ring
      _ ≤ X*(A*D) * (M * (M*X^4)^ν₀ / X^4) := mul_le_mul_of_nonneg_right hh (by positivity)
      _ = _ := by field_simp
  linarith only [hj,h,mul_le_mul_of_nonneg_left hl (show 0 ≤ 4*B*M by positivity)]

theorem band_fits (hU : 0 < U) (hM : 16*U ≤ M) (v : Velocity) :
    2*(U/(M * bracket v^4)) ≤ 1/8 := by
  have hX := one_le_pow₀ (bracket_ge_one v) (n := 4)
  have hp : 0 < M := by linarith only [hU,hM]
  have hv := bracket_pos v
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [hM,mul_le_mul_of_nonneg_left hX hp.le]

/-- At the critical exponent a weighted cubic bound absorbs every
sufficiently high peak away from the origin. The angular band and the
radial splitting both use the scale (f(v) ⟨v⟩⁴)⁻¹. -/
theorem high_velocity (hγ : VerySoft γ) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hcrit : γ+ν₀ = -2) (K B : ℝ) :
    ∃ R m : ℝ, 0 < R ∧ 0 < m ∧ ∀ {f : Velocity → ℝ} {c C a A L : ℝ} {v : Velocity},
      LogSlice f c C a A L → (∀ w, f w ≤ f v) →
      Expected volume (Relaxation.weight 2 f) K →
      Expected volume (fun w => bracket w ^ 12 * f w ^ 3) B →
      R ≤ bracket v → m ≤ f v → softQ b γ f v ≤ 2*b.betaTwo*f v := by
  obtain ⟨R,U,h⟩ := cuts K (2^12*B)
  have hU := h.angular
  let H := (∫ z, kernel γ 3 z) + 2^12*B
  let P := 4*b.betaTwo*H/(bandCost l U ν₀ * damping R)
  refine ⟨max R P,16*U,h.radius.trans_le (le_max_left _ _),by positivity,?_⟩
  intro f c C a A L v hf hm hk hB hv hM
  have hvR := (le_max_left _ _).trans hv
  have hvP := (le_max_right _ _).trans hv
  exact absorb_weighted_peak (hf.density.pos v) (bracket_pos v) b.second_pos.le
    (damping_pos h.radius) (bandCost_pos hb.lower_pos hU ν₀) hvP
    (convolution_match hγ hb.exponent.1 hcrit hf.density hf.continuous hm hB)
    (cube_collision h hγ hb hf hm hk hB hvR (band_fits hU hM v))

end Critical
end Continuation
end FengWangKac.Boltzmann
