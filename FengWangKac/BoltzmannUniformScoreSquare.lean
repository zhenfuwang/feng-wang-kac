import FengWangKac.BoltzmannUniformScoreBand

/-! # Recovering a single score from the jump of the two-particle score -/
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

def change (f : Velocity → ℝ) (x : Velocity) (s : ℝ) (J : Spin) :=
  Fisher.parallel f (x,partner x J) - Fisher.parallel f (Raw.jolt x s J,Raw.mate x s J)

def seed (f : Velocity → ℝ) (x : Velocity) (s : ℝ) (J : Spin) :=
  spot x (spoke J 0) * ‖logGradient f x‖^2 +
  2 * leg f x (logGradient f x) (-1) 0 J -
  2 * leg f x (logGradient f x) (sin (s/2)) (s/2 + π/2) J -
  2 * leg f x (logGradient f x) (-cos (s/2)) (s/2) J

theorem seed_le (f : Velocity → ℝ) (x : Velocity) (s : ℝ) (J : Spin) :
    seed f x s J ≤ spot x (spoke J 0) * ‖change f x s J‖^2 := by
  have he : seed f x s J = spot x (spoke J 0) *
      (2*⟪change f x s J,logGradient f x⟫_ℝ - ‖logGradient f x‖^2) := by
    simp only [change,Fisher.parallel,Raw.mate,Raw.jolt,partner_half]
    simp only [kick_half,partner,seed,leg,neg_smul,one_smul,sub_eq_add_neg,
      inner_add_left,inner_neg_left,real_inner_self_eq_norm_sq]
    ring
  rw [he]
  refine mul_le_mul_of_nonneg_left ?_ (spot_range _ _).1
  have hh := sq_nonneg ‖change f x s J - logGradient f x‖
  rw [norm_sub_sq_real] at hh
  linarith

theorem seed_integrable (hf : LogSlice f c C a A L) (x : Velocity) (s : ℝ) :
    Integrable (seed f x s) (spinLaw 0) :=
  ((((spot_spin x).mul_const _).add ((leg_integrable hf x _ _ _).const_mul 2)).sub
    ((leg_integrable hf x _ _ _).const_mul 2)).sub ((leg_integrable hf x _ _ _).const_mul 2)

def net (c₀ A₀ X r z : ℝ) := Spatial.core/2 * z^2 - (18/Spatial.core) * estimate c₀ A₀ X (4/r)^2

theorem seed_lower (hf : LogSlice f c C a A L) (hc : 0 < c₀) (ha : 0 < A₀)
    (hl : ∀ v, bell c₀ A₀ v ≤ f v) (hx : 1+‖x‖ ≤ X)
    (hr : r ∈ Ioc (0:ℝ) (1/2)) (hs : s ∈ Continuation.band r) :
    net c₀ A₀ X r ‖logGradient f x‖ ≤ ∫ J, seed f x s J ∂spinLaw 0 := by
  obtain ⟨_,hR,ht,hu⟩ := band_scales hr hs
  let ξ := logGradient f x
  have h₀ := (abs_le.mp (one_leg hf hc ha hl hx hR (t := -1) (by simpa using hR)
    (by simp) ξ 0)).1
  have h₁ := (abs_le.mp (one_leg hf hc ha hl hx hR ht (abs_sin_le_one _) ξ (s/2+π/2))).2
  have h₂ := (abs_le.mp (one_leg hf hc ha hl hx hR hu (by rw [abs_neg]; exact abs_cos_le_one _)
    ξ (s/2))).2
  have h₃ : net c₀ A₀ X r ‖ξ‖ ≤ Spatial.core * ‖ξ‖^2 - 6*‖ξ‖*estimate c₀ A₀ X (4/r) := by
    have h := core_pos
    unfold net
    field_simp
    linarith only [sq_nonneg (Spatial.core*‖ξ‖-6*estimate c₀ A₀ X (4/r))]
  have hA := (spot_spin x).mul_const (‖ξ‖^2)
  have hB := (leg_integrable hf x ξ (-1) 0).const_mul 2
  have hC := (leg_integrable hf x ξ (sin (s/2)) (s/2+π/2)).const_mul 2
  have hD := (leg_integrable hf x ξ (-cos (s/2)) (s/2)).const_mul 2
  unfold seed
  rw [integral_sub ((hA.add'' hB).sub' hC) hD,integral_sub (hA.add'' hB) hC,
    integral_add hA hB,integral_mul_const,spot_total]
  simp only [integral_const_mul]
  dsimp only [ξ] at h₀ h₁ h₂ h₃
  linarith only [h₀,h₁,h₂,h₃]

end UniformScore
end FengWangKac.Boltzmann.Continuation.Viscosity
