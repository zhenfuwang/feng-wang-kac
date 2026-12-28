import FengWangKac.BoltzmannAppendixSecondMajorant

/-! # Measurability and integrability for iterated velocity derivatives -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
namespace Regularized
namespace Transport
open Higher HigherBernstein Bernstein Decay
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x₀ y₀ z ξ η : Velocity} {h h₀ g₀ f₀ : Velocity → ℝ}
variable {D' U U' V₀ B' σ₀ σ₁ α₀ L₀ L₁ L₂ R₀ t₀ T₀ : ℝ}
variable {k₀ m₀ j₀ : ℕ} {u₀ : ℝ → Velocity → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ} {rates : ℕ → Rate}
variable {stops : ℕ → ℝ} {φ : ℕ → ℕ}
variable {ρ : Measure ℝ} {Λ Λ₀ P₀ : ℝ} {P : Velocity → ℝ} {I : Word} {j₁ j₂ : Fin 3}
variable {V₁ V₂ V₃ X₀ : Velocity} {F₀ F₁ F₂ : Frame} {x₁ x₂ z₀ : Spin} {r₁ r₂ α₁ α₂ N : ℝ}
variable {a₁ a₂ b₁ b₂ : Velocity} {𝒜 𝒝 : Bilinear} {𝒢 ℋ : Covector}
variable {ζ ι D₀ D₁ D₂ G₀ G₁ G₂ A₀ A₁ A₂ : ℝ}
variable {Φ Ψ Φ₁ Φ₂ : RayField} {y y₁ y₂ : RayPoint}

@[fun_prop] theorem continuous_twist (ξ : Velocity) : Continuous (fun F => twist F ξ) := by
  unfold twist
  fun_prop

@[fun_prop] theorem continuous_horizontal (ξ : Velocity) :
    Continuous (fun F => horizontal F ξ) :=
  continuous_const.prodMk (continuous_const.prodMk (continuous_twist ξ))

theorem fixed_measurable (hΦ : RegularField Φ) (γ : ℝ) (v ξ : Velocity) :
    AEStronglyMeasurable (sample (fixed Φ ξ) v) (spinLaw γ) :=
  (ContinuousLinearMap.apply ℝ ℝ (translate ξ)).continuous.comp_aestronglyMeasurable
    (derivative_measurable hΦ γ v)

theorem moving_measurable (hΦ : RegularField Φ) (γ : ℝ) (v ξ : Velocity) :
    AEStronglyMeasurable (sample (moving Φ γ ξ) v) (spinLaw γ) := by
  have hc : Continuous (fun x : Spin => translate ξ + horizontal x.2 ξ) :=
    continuous_const.add ((continuous_horizontal ξ).comp continuous_snd)
  have he : Continuous (fun p : (RayPoint →L[ℝ] ℝ) × RayPoint => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have hr : Measurable (fun x => radialOne γ x ξ) := by
    unfold radialOne
    fun_prop
  refine ((he.comp_aestronglyMeasurable
    ((derivative_measurable hΦ γ v).prodMk hc.aestronglyMeasurable)).add
      (hr.aestronglyMeasurable.mul (field_sample_measurable hΦ γ v))).congr ?_
  filter_upwards [spinLaw_pos γ] with x hx
  simp only [Pi.add_apply,Pi.mul_apply,sample,moving_node _ _ _ _ hx,steered,steerVector_node _ _ hx]

theorem sample_integrable (hγ : VerySoft γ)
    (hm : AEStronglyMeasurable (sample Φ v) (spinLaw γ))
    (hh : ∀ x : Spin, 0 < x.1 → |Φ (node v x)| ≤ M*reserve v x) :
    Integrable (sample Φ v) (spinLaw γ) :=
  ((reserve_int hγ v).const_mul M).mono' hm ((spinLaw_pos γ).mono fun x hx =>
    (Real.norm_eq_abs _).trans_le (hh x hx))

namespace RayDecay

theorem integrable (h : RayDecay Φ M) (hγ : VerySoft γ) (v : Velocity) :
    Integrable (sample Φ v) (spinLaw γ) :=
  sample_integrable hγ (field_sample_measurable h.regular _ _) (fun x _ => h.reserve_value v x)

theorem fixed_int (h : RayDecay Φ M) (hγ : VerySoft γ) (v : Velocity) (hξ : ‖ξ‖ = 1) :
    Integrable (sample (fixed Φ ξ) v) (spinLaw γ) :=
  sample_integrable hγ (fixed_measurable h.regular _ _ _) (fun x _ => h.fixed_bound v x hξ)

theorem moving_int (h : RayDecay Φ M) (hz : Vanishes Φ) (hγ : VerySoft γ)
    (v : Velocity) (hξ : ‖ξ‖ = 1) :
    Integrable (sample (moving Φ γ ξ) v) (spinLaw γ) :=
  sample_integrable hγ (moving_measurable h.regular _ _ _) (fun _ hx => h.moving_bound hz hγ v hx hξ)

theorem twice_fixed_int (h : RayDecay Φ M) (hγ : VerySoft γ) (v : Velocity)
    (hξ : ‖ξ‖ = 1) (hη : ‖η‖ = 1) :
    Integrable (sample (fixed (fixed Φ η) ξ) v) (spinLaw γ) :=
  sample_integrable hγ (fixed_measurable (regular_fixed h.smooth η) _ _ _)
    (fun x _ => h.twice_fixed v x hξ hη)

theorem mixed_int (h : RayDecay Φ M) (hf : Flat Φ) (hγ : VerySoft γ) (v : Velocity)
    (hξ : ‖ξ‖ = 1) (hη : ‖η‖ = 1) :
    Integrable (sample (moving (fixed Φ η) γ ξ) v) (spinLaw γ) :=
  sample_integrable hγ (moving_measurable (regular_fixed h.smooth η) _ _ _)
    (fun _ hx => h.mixed_bound hf hγ v hx hξ hη)

theorem twice_moving_int (h : RayDecay Φ M) (hz : Vanishes Φ) (hf : Flat Φ)
    (hγ : VerySoft γ) (v : Velocity) (hξ : ‖ξ‖ = 1) (hη : ‖η‖ = 1) :
    Integrable (sample (moving (moving Φ γ ξ) γ η) v) (spinLaw γ) :=
  sample_integrable hγ (moving_measurable (regular_moving h.smooth γ ξ) _ _ _)
    (fun _ hx => h.twice_bound hz hf hγ v hx hξ hη)

end RayDecay

end Transport
end Regularized
end Appendix

end FengWangKac.Boltzmann
