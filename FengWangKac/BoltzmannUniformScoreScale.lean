import FengWangKac.BoltzmannUniformScoreCoercive

/-! # Choosing the grazing scale separately at each velocity -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace UniformScore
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

theorem radius (hρ : ρ ∈ Ioc (0:ℝ) (1/2)) (hX : 1 ≤ X) (n : ℕ) :
    ρ/X^n ∈ Ioc (0:ℝ) (1/2) := by
  have hh := zero_lt_one.trans_le hX
  exact ⟨div_pos hρ.1 (by positivity), (div_le_self hρ.1.le (one_le_pow₀ hX)).trans hρ.2⟩

theorem scale_main (hρ : ρ ∈ Ioc (0:ℝ) (1/2)) (hk : ((k+3 : ℕ):ℝ) ≤ (n:ℝ)*ν₀)
    (hX : 1 ≤ X) (hP : 0 ≤ P) :
    X^k * (P * (2*X)^3 * (ρ/X^n)^ν₀) ≤ P * 2^3 * ρ^ν₀ := by
  have h₀ := zero_lt_one.trans_le hX
  have hr := hρ.1
  have h₁ : X^(k+3) ≤ (X^n)^ν₀ := by
    rw [← Real.rpow_natCast_mul h₀.le,← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hX hk
  rw [Real.div_rpow hr.le (by positivity)]
  suffices P * 2^3 * ρ^ν₀ * X^(k+3) / (X^n)^ν₀ ≤ P * 2^3 * ρ^ν₀ by
    rw [pow_add] at this
    exact le_trans (le_of_eq (by ring)) this
  rw [div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left h₁ (by positivity)

def momentIndex (k n : ℕ) := k + 10 + n*8

theorem momentIndex_pos (k n : ℕ) : 0 < momentIndex k n := by unfold momentIndex; omega

def remainder (c₀ A₀ ρ : ℝ) := error c₀ A₀ * 2^10 / ρ^8

theorem remainder_nonneg (c₀ A₀ ρ : ℝ) : 0 ≤ remainder c₀ A₀ ρ :=
  div_nonneg (mul_nonneg (error_nonneg _ _) (by norm_num)) (by positivity)

theorem scale_error (hX : 1 ≤ X) (k n : ℕ) (c₀ A₀ ρ : ℝ) :
    X^k * (error c₀ A₀ * (2*X)^10 / (ρ/X^n)^8) =
      remainder c₀ A₀ ρ * X^(momentIndex k n) := by
  have h₀ := zero_lt_one.trans_le hX
  unfold remainder momentIndex
  rw [pow_add,pow_add,pow_mul,div_pow,div_div_eq_mul_div]
  ring

theorem scaled (hf : LogSlice f c C a A L) (hc : 0 < c₀) (ha : 0 < A₀)
    (hl : ∀ v, bell c₀ A₀ v ≤ f v) (hγ : VerySoft γ)
    (hb : PowerAngles b β ν₀ (π/2) l D)
    (hρ : ρ ∈ Ioc (0:ℝ) (1/2)) (hk : ((k+3 : ℕ):ℝ) ≤ (n:ℝ)*ν₀)
    (hi : Integrable (Function.uncurry (diffusion γ f x)) (Spatial.angular b)) :
    bracket x^k * (f x * ‖logGradient f x‖^2) ≤
      factor c₀ A₀ l ν₀ * 2^3 * ρ^ν₀ * hour b γ f x +
        remainder c₀ A₀ ρ * Relaxation.weight (momentIndex k n) f x := by
  have hX := bracket_ge_one x
  have ht := bracket_pos x
  have hx : 1 + ‖x‖ ≤ 2*bracket x := by linarith [norm_le_bracket x]
  have he := coercive hf hc ha hl hγ hb hx (radius hρ hX n) hi
  refine (mul_le_mul_of_nonneg_left he (pow_nonneg ht.le k)).trans ?_
  rw [mul_add,← mul_assoc,← mul_assoc (bracket x^k) _ (f x),scale_error hX]
  refine add_le_add (mul_le_mul_of_nonneg_right
    (scale_main hρ hk hX (factor_pos hc hb.lower_pos A₀ ν₀).le)
    (hour_nonneg hf.density b γ x)) ?_
  exact (mul_assoc _ _ _).le

end UniformScore
end FengWangKac.Boltzmann.Continuation.Viscosity
