import FengWangKac.BoltzmannHSUbiChaos
import FengWangKac.BoltzmannWeightedEndpointLimit

/-! # Trading an inverse power of the relative speed against the Fisher weight -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology InnerProductSpace ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
open Fisher Fisher.Temporal JointEntropyPair Sharp Sums Appendix LongTime
open Appendix.ClassicalUpgrade

variable {c C a A L B K M R U T t s d δ ε τ γ l D ν₀ κ η ρ θ Λ H I : ℝ}
variable {f g h ψ ϕ : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n m r k j : ℕ} {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {W : Rate} {α q x y z F G r₀ : ℝ}
variable {X : Spin} {P : Spin × Velocity → ℝ} {p : Pair} {e : Event}
variable {Z Φ : ℝ → ℝ}
variable {J : ℝ} {W' : Rate} {E : Event → ℝ}

namespace WeightedRow
open Fisher.LocalCap
variable {ι : ℝ}

theorem slope_bound (hf : LogSlice f c C a A L) (hi : Expected volume
    (Nested.Endpoint.Polynomial.potential 0 (FisherAt f) w ι) I)
    (hp : Expected volume (rimPower (2*γ+2+ι) ρ f w) B)
    (hρ : 0 < ρ) (hΛ : 0 < Λ) :
    Expected (spinLaw γ) (rimSlope ρ f w) (Λ*I+Λ⁻¹*B) := by
  let G := fun z : Velocity => rim ρ ‖z‖ (Temporal.slope f (w-z) * ‖z‖)
  have hm : Measurable G :=
    rim_meas _ measurable_id.norm (((slope_continuous hf).measurable.comp
      (measurable_const.sub measurable_id)).mul measurable_id.norm)
  have he := expectedReflection hi w
  have heq (z : Velocity) : ‖w-z-w‖ = ‖z‖ := by rw [show w-z-w = -z by abel,norm_neg]
  simp only [Nested.Endpoint.Polynomial.potential,pow_zero,one_mul,heq,fisherAt_eq hf] at he
  have hh : Expected (powerLaw γ) G (Λ*I+Λ⁻¹*B) := by
    rw [powerLaw_expected]
    refine ((he.scale hΛ.le).add (hp.scale (inv_nonneg.mpr hΛ.le))).mono
      ((measurable_id.norm.pow_const _).mul hm)
      (fun _ => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (rim_nn _ _
        (mul_nonneg (slope_nonneg _ _) (norm_nonneg _)))) ?_
    intro z
    simp only [G,rimPower,potential,rim]
    split
    · rename_i h
      have hz := hρ.trans_le h
      have hy := young_slope hf (w-z) (Real.rpow_nonneg hz.le (γ+1+ι)) hΛ
      have hh := mul_le_mul_of_nonneg_right hy (Real.rpow_nonneg hz.le (-ι))
      have hx : ‖z‖^(γ+1+ι) * ‖z‖^(-ι) = ‖z‖^γ * ‖z‖ := by
        rw [← Real.rpow_add hz,add_neg_cancel_right,Real.rpow_add hz,Real.rpow_one]
      have hs : (‖z‖^(γ+1+ι))^2 * ‖z‖^(-ι) = ‖z‖^(2*γ+2+ι) := by
        rw [← Real.rpow_mul_natCast hz.le,Nat.cast_ofNat,← Real.rpow_add hz]
        ring_nf
      rw [mul_right_comm, hx, add_mul, mul_assoc Λ, mul_assoc Λ⁻¹,
        mul_right_comm ((‖z‖^(γ+1+ι))^2),hs] at hh
      exact le_trans (by ring_nf; exact le_rfl) hh
    have hn : 0 ≤ energyDensity (amplitude f) (w-z) := by unfold energyDensity; positivity
    rw [mul_zero,mul_zero,add_zero]
    positivity
  simpa only [G,rimSlope,partner,spoke_norm] using spinLaw_expected γ 0 hm hh

end WeightedRow
end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
