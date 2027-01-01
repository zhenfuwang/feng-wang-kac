import FengWangKac.BoltzmannSpatialAbove

/-! # One product estimate for angular turns and spatial increments -/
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

open Decay
variable {v₂ w₂ : Velocity} {P₁ P₂ P₃ P₄ : Spin → Velocity}

def toll (γ M δ r : ℝ) (f : Velocity → ℝ) (w y : Velocity) (J : Spin) :=
  4*M^2*r^δ * Raw.inner γ J +
    (2*M*r^δ * f w + 2*M * (|f y-f w|/(1+|J.1|)))

theorem slight (hf : Profile f M δ) (hr : 0 < r) (hd : 1 ≤ d)
    (hv : ‖v₁-v‖ ≤ r*d) :
    |f v₁ - f v| ≤ M*r^δ*d := by
  have hm := hf.pos
  have hh := Real.rpow_le_rpow (norm_nonneg _) hv hf.exponent.1
  rw [Real.mul_rpow hr.le (zero_le_one.trans hd)] at hh
  exact (hf.change _ _).trans ((mul_le_mul_of_nonneg_left
    (hh.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_self_of_one_le hd hf.exponent.2.le)
      (by positivity))) hm.le).trans_eq (mul_assoc _ _ _).symm)

theorem product_toll (hf : Profile f M δ) (hr : 0 < r) (hγ : VerySoft γ) (hJ : 0 < J.1)
    (hv : ‖v₁-v‖ ≤ r*(1+|J.1|)) (hw : ‖w₁-w‖ ≤ r*(1+|J.1|)) :
    |J.1^γ*(f v₁*f w₁ - f v*f w)| ≤ toll γ M δ r f w w₁ J := by
  have hm := hf.pos
  have hd : 1 ≤ 1+|J.1| := le_add_of_nonneg_right (abs_nonneg _)
  have hh := slight hf hr hd hv
  have hx := hf.nonneg w
  have he : |f v₁*f w₁ - f v*f w| ≤ M*r^δ*(1+|J.1|) * f w + M*|f w₁-f w| := by
    rw [show f v₁*f w₁ - f v*f w = (f v₁-f v)*f w + f v₁*(f w₁-f w) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg hx,abs_of_nonneg (hf.nonneg _)]
    exact add_le_add (mul_le_mul_of_nonneg_right hh hx)
      (mul_le_mul_of_nonneg_right (hf.upper _) (abs_nonneg _))
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ J.1^γ),toll]
  refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ J.1^γ)).trans ?_
  rcases lt_or_ge J.1 1 with hj|hj
  · have hi : Raw.inner γ J = J.1^γ := by
      rw [Raw.inner,localPower,spoke_norm,abs_of_pos hJ,indicator_of_mem (mem_Iio.mpr hj)]
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    rw [hi,mul_comm (4*M^2*r^δ)]
    have hd' : 1+|J.1| ≤ 2 := by rw [abs_of_pos hJ]; linarith
    have ha := mul_le_mul_of_nonneg_left hd' (show 0 ≤ M*r^δ by positivity)
    have h₁ := mul_le_mul ha (hf.upper w) hx (by positivity)
    have h₂ := mul_le_mul_of_nonneg_left ((slight hf hr hd hw).trans ha) hm.le
    exact mul_le_mul_of_nonneg_left (by linarith only [h₁,h₂]) (by positivity)
  refine le_add_of_nonneg_of_le (mul_nonneg (by positivity) (Raw.inner_nn _ _)) ?_
  rw [abs_of_pos hJ,mul_add]
  have ha := (Raw.far_weight hγ hj).2.2
  refine add_le_add ?_ ?_
  · linarith only [mul_le_mul_of_nonneg_right ha (show 0 ≤ M*r^δ*f w by positivity)]
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right ha (show 0 ≤ M*|f w₁-f w| by positivity)]

end Spatial
end FengWangKac.Boltzmann.Continuation.Viscosity
