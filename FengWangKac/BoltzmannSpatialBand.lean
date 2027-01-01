import FengWangKac.BoltzmannSpatialReturn
import FengWangKac.BoltzmannSpatialCommutator

/-! # A negative contribution on a band of grazing angles -/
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

theorem half_range (hr : 0 < r) (hK : 1 ≤ K) (ha : 2*(K*r) ≤ π/2)
    (hs : s ∈ Continuation.band (K*r)) : sin (s/2) ∈ Icc (K*r/4) (K*r) := by
  have hp : 0 < K*r := by positivity
  have ht := hp.trans hs.1
  have he := hs.2.trans ha
  have hh : s/π ≤ sin (s/2) := by
    simpa using mul_le_sin (x := s/2) (by linarith) (by linarith)
  refine ⟨le_trans ?_ hh,(Real.sin_le (by linarith : 0 ≤ s/2)).trans (by linarith [hs.2])⟩
  exact (div_le_div_of_nonneg_left hp.le pi_pos pi_le_four).trans
    (div_le_div_of_nonneg_right hs.1.le pi_pos.le)

theorem response_le (hf : Profile f M δ) (hr : 0 < r)
    (hX : 1+‖x‖ ≤ X) (hK : 1 ≤ K) (hh : ‖h‖ ≤ r)
    (ha : 2*(K*r) ≤ π/2) (hs : s ∈ Continuation.band (K*r)) :
    (∫ J, response (LocalMass.gap r h) f x s J ∂spinLaw 0) ≤ spread M δ X K r := by
  rw [response_eq hf.toDensity (probe_gap hr hh)]
  exact translated hf hr hX hK hh (half_range hr hK ha hs) _

theorem subtract_core (hd : Density f) (hp : Probe r ψ)
    (hc : 0 < c) (hl : ∀ w, ‖w‖ ≤ 10 → c ≤ f w) (hγ : VerySoft γ)
    (hX : 1+‖x‖ ≤ X) (hx : ∀ y, sample ψ f y ≤ sample ψ f x)
    (hi : Integrable (motion γ ψ f x s) (spinLaw 0)) :
    (∫ J, motion γ ψ f x s J ∂spinLaw 0) ≤
      c/(8*X)^3 * ((∫ J, response ψ f x s J ∂spinLaw 0)-core*sample ψ f x) := by
  have hj := response_int hd hp x s
  have hk := (spot_spin x).mul_const (sample ψ f x)
  rw [← spot_total x,← integral_mul_const,← integral_sub hj hk,← integral_const_mul]
  refine integral_mono hi ((hj.sub hk).const_mul _) fun J => ?_
  have hr : c/(8*X)^3 ≤ c/(8*(1+‖x‖))^3 :=
    div_le_div_of_nonneg_left hc.le (by positivity)
      (pow_le_pow_left₀ (by positivity) (by linarith) _)
  have hw := (mul_le_mul_of_nonneg_right hr (spot_range x (spoke J 0)).1).trans
    (spot_weight hd hc hl hγ x J)
  refine (mul_le_mul_of_nonpos_right hw (sub_nonpos.mpr (hx (x-Boltzmann.kick s J)))).trans_eq ?_
  dsimp only [Pi.sub_apply,response]
  ring

theorem band_decrease (hf : Profile f M δ) (hr : 0 < r)
    (hX : 1+‖x‖ ≤ X) (hK : 1 ≤ K) (hh : ‖h‖ ≤ r)
    (hc : 0 < c) (hl : ∀ w, ‖w‖ ≤ 10 → c ≤ f w) (hγ : VerySoft γ)
    (ha : 2*(K*r) ≤ π/2) (hs : s ∈ Continuation.band (K*r))
    (hx : ∀ y, sample (LocalMass.gap r h) f y ≤ sample (LocalMass.gap r h) f x)
    (hz : spread M δ X K r ≤ core/2 * sample (LocalMass.gap r h) f x)
    (hi : Integrable (motion γ (LocalMass.gap r h) f x s) (spinLaw 0)) :
    (∫ J, motion γ (LocalMass.gap r h) f x s J ∂spinLaw 0) ≤
      -(c/(8*X)^3 * (core/2 * sample (LocalMass.gap r h) f x)) := by
  have hp : 0 < X := by linarith [norm_nonneg x]
  have hu := (response_le hf hr hX hK hh ha hs).trans hz
  refine (subtract_core hf.toDensity (probe_gap hr hh) hc hl hγ hX hx hi).trans ?_
  rw [← mul_neg]
  exact mul_le_mul_of_nonneg_left (by linarith only [hu]) (by positivity)

end Spatial
end FengWangKac.Boltzmann.Continuation.Viscosity
