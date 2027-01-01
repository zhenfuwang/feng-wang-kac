import FengWangKac.BoltzmannSpatialError

/-! # Uniform translation of both factors in the frozen error -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace Spatial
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
open Comparison

def kernel (γ : ℝ) (f : Velocity → ℝ) (x : Velocity) (J : Spin) (v : Velocity) :=
  |J.1|^γ * (f v * (f (partner v J) - f (partner x J)))

def charge (γ M δ r : ℝ) (f : Velocity → ℝ) (x h w : Velocity) (J : Spin) :=
  3*M^2*r^δ * localPower γ (spoke J 0) +
    (M*r^δ * (f w + f (partner x J)) + M * |f (w+h) - f w|)

theorem charge_nn (hf : Profile f M δ) (hr : 0 < r) (γ : ℝ) (x h w : Velocity) (J : Spin) :
    0 ≤ charge γ M δ r f x h w J := by
  have hm := hf.pos
  exact add_nonneg (mul_nonneg (by positivity) (localPower_nonneg _ _))
    (add_nonneg (mul_nonneg (by positivity) (add_nonneg (hf.nonneg _) (hf.nonneg _)))
      (by positivity))

theorem Profile.increment (hf : Profile f M δ) (hh : ‖h‖ ≤ r) (v : Velocity) :
    |f (v+h) - f v| ≤ M*r^δ := by
  refine (hf.change _ _).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (norm_nonneg _) ?_ hf.exponent.1) hf.pos.le)
  rwa [add_sub_cancel_left]

theorem kernel_shift (hf : Profile f M δ) (hr : 0 < r) (hh : ‖h‖ ≤ r) (hγ : VerySoft γ)
    (x v : Velocity) (J : Spin) :
    |kernel γ f x J v - kernel γ f x J (v+h)| ≤
      charge γ M δ r f x h (partner v J) J := by
  have hm := hf.pos
  let w := partner v J
  let y := partner x J
  let C := M*r^δ * (f w + f y) + M * |f (w+h) - f w|
  have hx : 0 ≤ C := add_nonneg (mul_nonneg (by positivity)
    (add_nonneg (hf.nonneg _) (hf.nonneg _))) (by positivity)
  have h₁ : |f w - f y| ≤ f w + f y := by
    simpa only [abs_of_nonneg (hf.nonneg _)] using abs_sub (f w) (f y)
  have he : |f v * (f w - f y) - f (v+h) * (f (w+h) - f y)| ≤ C := by
    rw [abs_sub_comm,show f (v+h) * (f (w+h)-f y)-f v*(f w-f y) =
      (f (v+h)-f v)*(f w-f y)+f (v+h)*(f (w+h)-f w) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (hf.nonneg _)]
    exact add_le_add (mul_le_mul (hf.increment hh v) h₁ (abs_nonneg _) (by positivity))
      (mul_le_mul_of_nonneg_right (hf.upper _) (abs_nonneg _))
  rw [kernel,kernel,← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ |J.1|^γ),
    show partner (v+h) J = w+h by unfold w partner; abel]
  refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ |J.1|^γ)).trans ?_
  change _ ≤ 3*M^2*r^δ * localPower γ (spoke J 0) + C
  rcases lt_or_ge |J.1| 1 with hj|hj
  · have ha := Morrey.local_loss (z := spoke J 0) zero_lt_one (le_refl (1:ℝ))
      (by rwa [spoke_norm]) γ
    simp only [spoke_norm,Real.one_rpow,inv_one,one_smul,one_mul,mul_one] at ha
    have hb : C ≤ 3*M^2*r^δ := by
      have hu := mul_le_mul_of_nonneg_left (add_le_add (hf.upper w) (hf.upper y))
        (by positivity : 0 ≤ M*r^δ)
      have hv := mul_le_mul_of_nonneg_left (hf.increment hh w) hm.le
      unfold C
      linarith only [hu,hv]
    refine le_add_of_le_of_nonneg ?_ hx
    rw [mul_comm]
    exact mul_le_mul hb ha (by positivity) (by positivity)
  exact le_add_of_nonneg_of_le (mul_nonneg (by positivity) (localPower_nonneg _ _))
    (mul_le_of_le_one_left hx (Real.rpow_le_one_of_one_le_of_nonpos hj
      (by linarith [hγ.2])))

end Spatial
end FengWangKac.Boltzmann.Continuation.Viscosity
