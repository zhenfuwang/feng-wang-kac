import FengWangKac.BoltzmannRapidFisherLocal
import FengWangKac.BoltzmannRapidFisherLeg

/-! # A logarithmic estimate normalized by the translated density average -/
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

theorem point_log (hf : PositiveDensity f) (hc : 0 < c₀) (ha : 0 < A₀)
    (hl : ∀ v, bell c₀ A₀ v ≤ f v) (ht : |t| ≤ 1) (hx : 1+‖x‖ ≤ 2*X)
    (hy : ‖y‖ ≤ 20*X) (hz : 1 ≤ Z) :
    |logDensity f (x+t • y)| ≤ f (x+t • y)/Z^4 + (4*Z + |log c₀| + A₀*(22*X)^2) := by
  have hs : ‖t • y‖ ≤ ‖y‖ := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) ht
  have hv : ‖x+t • y‖ ≤ 22*X := (norm_add_le _ _).trans (by linarith)
  let v := x+t • y
  have hp := hf.pos v
  have he := Real.log_le_log (by unfold bell; positivity : 0 < bell c₀ A₀ v) (hl v)
  rw [bell,Real.log_mul hc.ne' (Real.exp_pos _).ne',Real.log_exp] at he
  have hw := zero_lt_one.trans_le hz
  have hd : 0 < f v / Z^4 := by positivity
  have hq := Real.log_le_self hd.le
  rw [Real.log_div hp.ne' (by positivity),Real.log_pow] at hq
  norm_num at hq
  change |log (f v)| ≤ f v/Z^4 + _
  exact abs_le.mpr ⟨by linarith only [he,hd,neg_le_abs (log c₀),hw,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg v) hv 2) ha.le],
    by linarith only [hq,Real.log_le_self hw.le,abs_nonneg (log c₀),
      mul_nonneg ha.le (sq_nonneg (22*X))]⟩

def price (c₀ A₀ : ℝ) := 4^3 + unitVolume * (4+|log c₀|+A₀*22^2)

theorem price_pos (c₀ : ℝ) (ha : 0 < A₀) : 0 < price c₀ A₀ := by
  have := unitVolume_pos
  unfold price
  positivity

theorem log_algebra (hX : 1 ≤ X) (hz : 1 ≤ Z) (ha : 0 < A₀) (c₀ : ℝ) (n : ℕ) :
    (4*X^n)^3 + (π*4/3*(20*X)^3)*(4*Z + |log c₀| + A₀*(22*X)^2) ≤
      price c₀ A₀ * X^(5+n*3) * Z := by
  have hx := zero_lt_one.trans_le hX
  have hw := zero_lt_one.trans_le hz
  have he : 4*Z + |log c₀| + A₀*(22*X)^2 ≤ (4+|log c₀|+A₀*22^2)*X^2*Z := by
    have hq : 1 ≤ X^2 := one_le_pow₀ hX
    linarith only [le_mul_of_one_le_left hw.le hq,
      le_mul_of_one_le_right (abs_nonneg (log c₀)) (one_le_mul_of_one_le_of_one_le hq hz),
      le_mul_of_one_le_right (by positivity : 0 ≤ A₀ * X^2) hz]
  refine (add_le_add (le_refl ((4*X^n)^3)) (mul_le_mul_of_nonneg_left he (by positivity))).trans ?_
  unfold price unitVolume
  rw [pow_add,pow_mul X n]
  linarith only [le_mul_of_one_le_right (pow_nonneg (pow_nonneg hx.le n) 3)
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hX (n := 5)) hz),
    le_mul_of_one_le_right (by positivity :
      0 ≤ π*X^5*(4+|log c₀|+A₀*22^2)*Z) (one_le_pow₀ (one_le_pow₀ hX (n := n)) (n := 3))]

end RapidFisher
end FengWangKac.Boltzmann.Continuation.Viscosity
