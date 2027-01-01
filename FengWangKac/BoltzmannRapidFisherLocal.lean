import FengWangKac.BoltzmannRapidFisherAverage

/-! # One common local mass estimate for the three velocities in a collision -/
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

def scale (ρ : ℝ) (f : Velocity → ℝ) (x : Velocity) := √(√(1+average ρ f x))

theorem scale_one (hf : PositiveDensity f) (ρ : ℝ) (x : Velocity) : 1 ≤ scale ρ f x := by
  have he := (le_add_of_nonneg_right (a := (1:ℝ)) (average_nn hf ρ x))
  simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (Real.sqrt_le_sqrt he)

theorem fourth (hf : PositiveDensity f) (ρ : ℝ) (x : Velocity) :
    scale ρ f x ^ 4 = 1+average ρ f x := by
  have := average_nn hf ρ x
  rw [scale,show 4 = 2*2 by decide,pow_mul,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]

def Window (ρ X : ℝ) (n : ℕ) (t : ℝ) : Prop :=
  (|t| * X ≤ ρ ∧ 1 ≤ 4 / (ρ/X^n) * |t|) ∨ 1/2 ≤ |t|

theorem allowed (hX : 1 ≤ X) (hn : 1 ≤ n) (hρ : ρ ∈ Ioc (0:ℝ) (1/2))
    (hs : s ∈ Continuation.band (ρ/X^n)) :
    Window ρ X n (-1) ∧ Window ρ X n (sin (s/2)) ∧ Window ρ X n (-cos (s/2)) := by
  have h := UniformScore.radius hρ hX n
  obtain ⟨h₀,_,ht,_⟩ := band_scales h hs
  refine ⟨Or.inr (by norm_num),Or.inl ⟨?_,ht⟩,Or.inr ?_⟩
  · have hx : X ≤ X^n := by simpa using pow_le_pow_right₀ hX hn
    have hh : |sin (s/2)| ≤ ρ/X^n := abs_sin_le_abs.trans (by
      rw [abs_of_nonneg (half_pos h₀.1).le]
      linarith only [hs.2])
    exact (mul_le_mul hh hx (zero_le_one.trans hX) h.1.le).trans_eq
      (div_mul_cancel₀ _ (zero_lt_one.trans_le (one_le_pow₀ hX)).ne')
  rw [abs_neg]
  exact h₀.half_lower.trans (le_abs_self _)

theorem local_mass (hf : LogSlice f c C a A L) (hρ : 0 < ρ) (ht : 0 < |t|)
    (hx : 1 ≤ X) (h : Window ρ X n t) (x : Velocity) :
    (∫ y in closedBall (0:Velocity) (20*X), f (x+t • y)) ≤ (4*X^n)^3 * scale ρ f x^4 := by
  have hp := zero_lt_one.trans_le hx
  rw [fourth hf.density]
  have h₀ := average_nn hf.density ρ x
  rcases h with h|h
  · refine (average_compare hf hρ ht h.1 x).trans (mul_le_mul ?_
      (le_add_of_nonneg_left zero_le_one) h₀ (by positivity))
    have h₁ : |t/ρ|⁻¹ ≤ 4*X^n := by
      rw [inv_le_iff_one_le_mul₀ (abs_pos.mpr (div_ne_zero (abs_pos.mp ht) hρ.ne')),
        abs_div,abs_of_pos hρ]
      exact h.2.trans_eq (by field_simp)
    rw [← inv_pow]
    exact pow_le_pow_left₀ (by positivity) h₁ 3
  have hi := (hf.density.integrable.comp_add_left x).comp_smul (abs_pos.mp ht)
  refine (setIntegral_le_integral hi (ae_of_all _ fun _ => (hf.density.pos _).le)).trans ?_
  rw [affine_mass hf.density x t]
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right h₀))
  rw [inv_le_iff_one_le_mul₀ (by positivity),← mul_pow]
  exact one_le_pow₀ (by linarith only [mul_le_mul_of_nonneg_right (one_le_pow₀ hx (n := n)) ht.le,h])

end RapidFisher
end FengWangKac.Boltzmann.Continuation.Viscosity
