import FengWangKac.BoltzmannRapidFisherCoercive

/-! # Optimal inverse square cost of angular localization -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace RapidFisher
open LocalMass LocalMass.Interior LocalMass.Interior.Bootstrap
open LocalMass.Interior.Bootstrap.Flow
open Appendix.ClassicalUpgrade hiding sample
open EndpointStrip
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {X Y : ℝ}
variable {j k : ℕ} {H N Z G E P Q p q θ ξ α₀ β₀ δ₀ : ℝ}
variable {h y z x₁ v₁ w₁ : Velocity} {J J' : Spin} {ψ χ : Velocity → ℝ}
variable {F : Spin × Velocity → ℝ} {U : Velocity → ℝ} {A₀ : Spin → ℝ}
variable {e e' σ : Direction} {L₀ V W : Frame} {H₀ : Velocity → ℝ}
open Fisher Fisher.LocalCap Appendix.Regularized Appendix.Regularized.Transport
open Spatial
variable {d₀ c₀ C₀ a₀ A₀ L₁ X₀ R₀ ρ₀ α₁ β₁ : ℝ} {ξ ζ : Velocity} {j₀ : ℕ}
open UniformScore
variable {X₁ S₀ X₂ Y₀ : ℝ}

def bill₂ (c₀ A₀ : ℝ) := 36 / Spatial.core^2 * (18 * 4 * price c₀ A₀)^2

theorem bill₂_nn (c₀ A₀ : ℝ) : 0 ≤ bill₂ c₀ A₀ := by
  unfold bill₂
  positivity

theorem cost_identity (X ρ Z c₀ A₀ : ℝ) (k n : ℕ) :
    X^k * (36 / Spatial.core^2 * (legPrice c₀ A₀ X ρ Z n)^2) =
    bill₂ c₀ A₀ / ρ^2 * X^(momentIndex k n) * Z^2 := by
  unfold bill₂ legPrice momentIndex
  rw [div_div_eq_mul_div]
  simp only [pow_add, pow_mul]
  ring

theorem scaled_local (hf : LogSlice f c C a A L) (hc : 0 < c₀) (ha : 0 < A₀)
    (hl : ∀ v, bell c₀ A₀ v ≤ f v) (hγ : VerySoft γ)
    (hb : PowerAngles b β ν₀ (π/2) l D)
    (hρ : ρ ∈ Ioc (0:ℝ) (1/2)) (hn : 1 ≤ n)
    (hk : ((k+3 : ℕ):ℝ) ≤ (n:ℝ)*ν₀)
    (hi : Integrable (Function.uncurry (diffusion γ f x)) (Spatial.angular b)) :
    bracket x^k * (f x * ‖logGradient f x‖^2) ≤
      UniformScore.factor c₀ A₀ l ν₀ * 2^3 * ρ^ν₀ * hour b γ f x +
        bill₂ c₀ A₀ / ρ^2 * (bracket x^(momentIndex k n) * f x * scale ρ f x^2) := by
  have hX := bracket_ge_one x
  have ht := bracket_pos x
  have hx : 1 + ‖x‖ ≤ 2*bracket x := by linarith [norm_le_bracket x]
  have he := coercive_local hf hc ha hl hγ hb hX hx hn hρ rfl hi
  refine (mul_le_mul_of_nonneg_left he (pow_nonneg ht.le k)).trans ?_
  rw [mul_add,← mul_assoc,← mul_assoc (bracket x^k) _ (f x),cost_identity]
  refine add_le_add (mul_le_mul_of_nonneg_right
    (scale_main hρ hk hX (factor_pos hc hb.lower_pos A₀ ν₀).le)
    (hour_nonneg hf.density b γ x)) ?_
  exact le_of_eq (by ring)

end RapidFisher
end FengWangKac.Boltzmann.Continuation.Viscosity
