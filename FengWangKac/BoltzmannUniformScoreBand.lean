import FengWangKac.BoltzmannUniformScoreDisintegrate
import FengWangKac.BoltzmannSpatialBand

/-! # Polynomial cost of three averaged gradients in a grazing angular band -/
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

def unitPrice (c₀ A₀ : ℝ) := 18*(1+π*4/3*10^3*(|log c₀|+A₀*11^2))

def estimate (c₀ A₀ X R : ℝ) := unitPrice c₀ A₀ * R^4 * X^5

theorem bill_bound (ha : 0 < A₀) (hX : 1 ≤ X) (hR : 1 ≤ R) (ht : 1 ≤ R*|t|) :
    18*R*bill c₀ A₀ X t ≤ estimate c₀ A₀ X R := by
  have hp := zero_lt_one.trans_le hX
  have hq := zero_lt_one.trans_le hR
  have hu : 0 < |t| := pos_of_mul_pos_right (zero_lt_one.trans_le ht) hq.le
  have h₀ : (|t|^3)⁻¹ ≤ R^3 := by
    rw [inv_le_iff_one_le_mul₀ (by positivity),← mul_pow]
    exact one_le_pow₀ ht
  have h₁ : |log c₀|+A₀*(11*X)^2 ≤ (|log c₀|+A₀*11^2)*X^2 := by
    linarith only [le_mul_of_one_le_right (abs_nonneg (log c₀)) (show 1 ≤ X^2 from one_le_pow₀ hX)]
  have h₂ : R ≤ R^4 := by simpa only [pow_one] using
    (pow_le_pow_right₀ hR (by decide : 1 ≤ 4))
  have h₃ := mul_le_mul_of_nonneg_left h₁
    (by positivity : 0 ≤ 18*R*(π*4/3*(10*X)^3))
  have h₄ := mul_le_mul_of_nonneg_right h₂
    (show 0 ≤ 18*(π*4/3*(10*X)^3)*((|log c₀|+A₀*11^2)*X^2) by positivity)
  have h₅ := le_mul_of_one_le_right (pow_nonneg hq.le 4) (show 1 ≤ X^5 from one_le_pow₀ hX)
  unfold bill estimate unitPrice
  linarith only [mul_le_mul_of_nonneg_left h₀ hq.le,h₃,h₄,h₅]

theorem one_leg (hf : LogSlice f c C a A L) (hc : 0 < c₀) (ha : 0 < A₀)
    (hl : ∀ v, bell c₀ A₀ v ≤ f v) (hx : 1+‖x‖ ≤ X) (hR : 1 ≤ R)
    (ht : 1 ≤ R*|t|) (ht' : |t| ≤ 1) (ξ : Velocity) (s : ℝ) :
    |∫ J, leg f x ξ t s J ∂spinLaw 0| ≤ ‖ξ‖*estimate c₀ A₀ X R := by
  have hp := zero_lt_one.trans_le hR
  have hq := pos_of_mul_pos_right (zero_lt_one.trans_le ht) hp.le
  have h₁ := leg_bound hf hc ha hl ⟨hq,ht'⟩ hx ξ s
  have h₂ := bill_bound (c₀ := c₀) ha ((le_add_of_nonneg_right (norm_nonneg x)).trans hx) hR ht
  exact (le_mul_of_one_le_left (abs_nonneg _) ht).trans (by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left h₁ hp.le).trans (by
      linarith only [mul_le_mul_of_nonneg_left h₂ (norm_nonneg ξ)]))

theorem band_scales (hr : r ∈ Ioc (0:ℝ) (1/2)) (hs : s ∈ Continuation.band r) :
    FoldAngle s ∧ 1 ≤ 4/r ∧ 1 ≤ 4/r*|sin (s/2)| ∧ 1 ≤ 4/r*|-cos (s/2)| := by
  have hp := hr.1
  have ht : 2*r ≤ π/2 := by linarith only [hr.2,two_le_pi]
  have hf : FoldAngle s := ⟨hp.trans hs.1,hs.2.trans ht⟩
  have h₀ : r/4 ≤ sin (s/2) := by
    simpa only [one_mul] using (half_range (K := 1) (s := s) hp le_rfl (by rwa [one_mul]) (by rwa [one_mul])).1
  refine ⟨hf,(one_le_div hp).mpr (by linarith [hr.2]),?_,?_⟩
  · rw [div_mul_eq_mul_div,one_le_div hp]
    linarith only [h₀,le_abs_self (sin (s/2))]
  rw [div_mul_eq_mul_div,one_le_div hp,abs_neg]
  linarith only [hr.2,hf.half_lower,le_abs_self (cos (s/2))]

end UniformScore
end FengWangKac.Boltzmann.Continuation.Viscosity
