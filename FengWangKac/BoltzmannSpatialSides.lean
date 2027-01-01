import FengWangKac.BoltzmannSpatialRim

/-! # Pointwise comparison at either end of a large relative velocity event -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace Spatial
open LocalMass LocalMass.Interior LocalMass.Interior.Bootstrap
open LocalMass.Interior.Bootstrap.Flow
open Appendix.ClassicalUpgrade
open EndpointStrip
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {X Y : ℝ}
variable {j k : ℕ} {H N Z G E P Q p q θ ξ α₀ β₀ δ₀ : ℝ}
variable {h y z x₁ v₁ w₁ : Velocity} {J J' : Spin} {ψ χ : Velocity → ℝ}
variable {F : Spin × Velocity → ℝ} {U : Velocity → ℝ} {A₀ : Spin → ℝ}

def error (γ s : ℝ) (ψ f : Velocity → ℝ) (x : Velocity) (z : Spin × Velocity) :=
  |z.1.1|^γ * |LocalMass.kick ψ x z.2 (Boltzmann.kick s z.1)| *
    |f (partner z.2 z.1) - f (partner x z.1)|

theorem error_nn : 0 ≤ error γ s ψ f x (J,v) := by unfold error; positivity

theorem incoming (hγ : VerySoft γ) (hR : R ∈ Ioc (0:ℝ) 1) (hs : FoldAngle s)
    (hp : Probe r ψ) (hd : R ≤ |J.1|) (f : Velocity → ℝ) (x v : Velocity) :
    error γ s ψ f x (J,v) ≤ fee γ R r s f x v J := by
  refine (mul_le_mul_of_nonneg_right (coefficient hγ hR hs hp hd x v)
    (abs_nonneg (f (partner v J)-f (partner x J)))).trans ?_
  rw [fee,mul_add,mul_assoc]
  exact le_add_of_nonneg_right (mul_nonneg (Real.rpow_nonneg hR.1.le _)
    (mul_nonneg (by norm_num) (Raw.turn_nonneg _ _ _ _)))

theorem recoil_cost (hγ : VerySoft γ) (hR : R ∈ Ioc (0:ℝ) 1)
    (hp : Probe r ψ) (hd : R ≤ |J.1|) (f : Velocity → ℝ)
    (x v : Velocity) :
    |J.1|^γ * |LocalMass.kick ψ x v (Boltzmann.kick s J)| *
        |f (Raw.mate y s J)-f (partner y J)| ≤ R^γ * (4*Raw.turn f y s J) := by
  have hn := Raw.turn_nonneg f y s J
  have hd' : 0 < 1+|J.1| := by positivity
  have he : |f (Raw.mate y s J)-f (partner y J)| = (1+|J.1|) * Raw.turn f y s J := by
    rw [Raw.turn,mul_div_cancel₀ _ hd'.ne']
  rw [he]
  have hh := mul_le_mul (radial hγ hR hd).2 (change_cap hp x v (Boltzmann.kick s J))
    (abs_nonneg _) (mul_nonneg zero_le_two (Real.rpow_nonneg hR.1.le _))
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right hh hn).trans_eq (by ring))
  ring

theorem outgoing_cost (hγ : VerySoft γ) (hR : R ∈ Ioc (0:ℝ) 1) (hs : FoldAngle s)
    (hp : Probe r ψ) (hd : R ≤ |J.1|) (f : Velocity → ℝ) (x v : Velocity) :
    error γ s ψ f x (J,v) ≤ fee γ R r s f x (v+Boltzmann.kick s J) J := by
  let y := v+Boltzmann.kick s J
  have he : partner v J = Raw.mate y s J := by unfold y Raw.mate partner; abel
  have hh := abs_sub_le (f (partner v J)) (f (partner y J)) (f (partner x J))
  unfold error
  dsimp only
  refine (mul_le_mul_of_nonneg_left hh (by positivity :
    0 ≤ |J.1|^γ * |LocalMass.kick ψ x v (Boltzmann.kick s J)|)).trans ?_
  rw [mul_add,add_comm,fee,mul_add]
  refine add_le_add ?_ ?_
  · rw [← mul_assoc (R^γ)]
    exact mul_le_mul_of_nonneg_right (coefficient hγ hR hs hp hd x v) (abs_nonneg _)
  rw [he]
  exact recoil_cost hγ hR hp hd f x v

end Spatial
end FengWangKac.Boltzmann.Continuation.Viscosity
