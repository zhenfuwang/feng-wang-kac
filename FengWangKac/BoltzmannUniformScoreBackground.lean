import FengWangKac.BoltzmannUniformScoreFrame

/-! # Controlling the localized score test by the original center cost -/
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
open Spatial (core)
variable {d₀ c₀ C₀ a₀ A₀ L₁ X₀ R₀ ρ₀ α₁ β₁ : ℝ} {ξ ζ : Velocity} {j₀ : ℕ}

def ground (c₀ A₀ : ℝ) := c₀ * exp (-A₀*10^2) / (4*8^3)

theorem ground_pos (hc : 0 < c₀) (A₀ : ℝ) : 0 < ground c₀ A₀ := by
  unfold ground
  positivity

theorem localized (hf : LogSlice f c C a A L) (hc : 0 < c₀) (ha : 0 < A₀)
    (hl : ∀ v, bell c₀ A₀ v ≤ f v) (hγ : VerySoft γ)
    (hx : 1+‖x‖ ≤ X) (s : ℝ) (J : Spin) :
    ground c₀ A₀ / X^3 * f x * seed f x s J ≤ diffusion γ f x s J := by
  have hp : 0 < X := by linarith [norm_nonneg x]
  have hq := hf.density.pos x
  have hz := ground_pos hc A₀
  have hd : Density f := ⟨hf.continuous.measurable,fun v => (hf.density.pos v).le,
    hf.density.integrable,hf.density.mass⟩
  have hh : ∀ v : Velocity, ‖v‖ ≤ 10 → c₀*exp (-A₀*10^2) ≤ f v := by
    intro v hv
    refine le_trans ?_ (hl v)
    unfold bell
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (pow_le_pow_left₀ (norm_nonneg _) hv _) (by linarith))) hc.le
  have ht : c₀*exp (-A₀*10^2)/(8*X)^3 * spot x (spoke J 0) ≤
      |J.1|^γ * f (partner x J) := by
    refine le_trans ?_ (spot_weight hd (by positivity) hh hγ x J)
    have := (spot_range x (spoke J 0)).1
    gcongr
  have hy : 0 ≤ |J.1|^γ * (product f f (Raw.jolt x s J,Raw.mate x s J)) :=
    mul_nonneg (by positivity) (product_pos hf.density _).le
  refine (mul_le_mul_of_nonneg_left (seed_le f x s J) (by positivity :
    0 ≤ ground c₀ A₀ / X^3 * f x)).trans ?_
  rw [diffusion,← mul_assoc,← mul_assoc (|J.1|^γ)]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have he : ground c₀ A₀ / X^3 * f x * spot x (spoke J 0) =
      c₀*exp (-A₀*10^2)/(8*X)^3 * spot x (spoke J 0) * f x / 4 := by
    unfold ground
    ring
  rw [he,show product f f (x,partner x J) = f x * f (partner x J) from rfl]
  linarith only [mul_le_mul_of_nonneg_right ht hq.le,hy]

theorem fiber_lower (hf : LogSlice f c C a A L) (hc : 0 < c₀) (ha : 0 < A₀)
    (hl : ∀ v, bell c₀ A₀ v ≤ f v) (hγ : VerySoft γ)
    (hx : 1+‖x‖ ≤ X) (hr : r ∈ Ioc (0:ℝ) (1/2)) (hs : s ∈ Continuation.band r)
    (hi : Integrable (diffusion γ f x s) (spinLaw 0)) :
    ground c₀ A₀ / X^3 * f x * net c₀ A₀ X r ‖logGradient f x‖ ≤
      ∫ J, diffusion γ f x s J ∂spinLaw 0 := by
  have hp : 0 < X := by linarith [norm_nonneg x]
  refine (mul_le_mul_of_nonneg_left (seed_lower hf hc ha hl hx hr hs)
    (mul_nonneg (div_nonneg (ground_pos hc A₀).le (by positivity)) (hf.density.pos x).le)).trans ?_
  rw [← integral_const_mul]
  exact integral_mono ((seed_integrable hf x s).const_mul _) hi (localized hf hc ha hl hγ hx s)

end UniformScore
end FengWangKac.Boltzmann.Continuation.Viscosity
