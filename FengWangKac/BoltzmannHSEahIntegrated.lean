import FengWangKac.BoltzmannHSEahBudget

/-! # Integrating the nearby partner budget before the test velocity -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LocalMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}

variable {p q : Pair} {δ₀ R₀ C₀ C₁ κ₀ : ℝ}
open Fisher.LocalCap

theorem rescaled_ball (hf : Slice f ν₀ X B P) (hr : 0 < r)
    (hL : 1 ≤ L) (hx : ‖x‖ ≤ X) :
    Expected (volume.restrict (closedBall x (L*r))) (fun w => r^(-(2+ν₀))*f w)
      (L^(2+ν₀)*envelope X (2+ν₀) (L*r) f) := by
  have h₁ : 0 < L := zero_lt_one.trans_le hL
  refine ⟨(hf.basic.integrable.const_mul _).integrableOn,?_⟩
  rw [integral_const_mul]
  have hh := mul_le_mul_of_nonneg_left
    (at_le hf.basic.integrable (2+ν₀) (mul_pos h₁ hr) hx)
    (by positivity : 0 ≤ L^(2+ν₀))
  rw [Nested.Endpoint.series,Nested.Endpoint.powerAt,Real.mul_rpow h₁.le hr.le,
    ← mul_assoc,← mul_assoc,← Real.rpow_add h₁,add_neg_cancel,Real.rpow_zero,one_mul] at hh
  exact hh

theorem nearby_expected (hf : Slice f ν₀ X B P) (hr : 0 < r) (hη : 0 < η)
    (hL : 1 ≤ L) (hx : ‖x‖ ≤ X) (hv : ‖v‖ ≤ X+1) (hγ : γ = -2-2*ν₀) :
    Expected (volume.restrict (closedBall x (L*r)))
      (fun w => r^ν₀ * (fee γ (v,w)/r) * f w) (nearby f γ ν₀ X B P L η r) := by
  have hi : Expected (volume.restrict (closedBall x (L*r))) (weightedMass f v ν₀) (B*P) :=
    ⟨(hf.near hv).integrable.integrableOn,(setIntegral_le_integral
      (hf.near hv).integrable (ae_of_all _ (hf.weighted_nn v))).trans (hf.near hv).le⟩
  have hh := (hi.scale (show 0 ≤ η^(1-ν₀) by positivity)).add
    ((rescaled_ball hf hr hL hx).scale (show 0 ≤ η^(γ+1) by positivity))
  unfold nearby
  rw [mul_assoc (η^(γ+1))]
  refine hh.mono ?_ (fun w => mul_nonneg (mul_nonneg (by positivity)
    (div_nonneg (fee_nn _ _) hr.le)) (hf.basic.nonneg w)) fun w => ?_
  · exact (measurable_const.mul (((fee_meas γ).comp
      (measurable_const.prodMk measurable_id)).div_const _)).mul hf.basic.measurable
  exact (split_fee hf hr hη hγ v w).trans_eq (by ring)

theorem nearby_tested (hb : Charges b ν₀ G) (hγ : γ = -2-2*ν₀)
    (hf : Slice f ν₀ X B P) (hp : Probe r ψ) (hη : 0 < η)
    (hL : 1 ≤ L) (hx : ‖x‖ ≤ X) (hv : ‖v‖ ≤ X+1) :
    Expected (volume.restrict (closedBall x (L*r)))
      (fun w => |r^ν₀ * tested b γ ψ f x (v,w)|)
      (f v * G * nearby f γ ν₀ X B P L η r) := by
  have hi := (nearby_expected hf hp.radius hη hL hx hv hγ).scale
    (mul_nonneg (hf.basic.nonneg v) (zero_le_one.trans hb.size))
  refine hi.mono (measurable_const.mul ((tested_meas hf.basic b γ hp x).comp
    (measurable_const.prodMk measurable_id))).abs (fun _ => abs_nonneg _) ?_
  intro w
  have hr := hp.radius
  rw [tested,abs_mul,abs_mul,abs_of_nonneg (hf.basic.pair_nonneg _),
    abs_of_nonneg (by positivity : 0 ≤ r^ν₀)]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (hb.effect_bound hp γ x (v,w)) (hf.basic.pair_nonneg _))
    (by positivity : 0 ≤ r^ν₀)).trans_eq (by unfold product; dsimp; ring)

end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
