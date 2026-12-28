import FengWangKac.BoltzmannAppendixMixedMotion

/-! # Transfer of a mixed velocity derivative across the singular spin integral -/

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

def sample (Φ : RayField) (v : Velocity) (x : Spin) := Φ (node v x)

theorem move_once (hΦ : RegularField Φ) (hγ : VerySoft γ) (hξ : ‖ξ‖ = 1)
    (hd : Damped Φ v)
    (hp : Integrable (sample (fixed Φ ξ) v) (spinLaw γ))
    (hq : Integrable (sample (moving Φ γ ξ) v) (spinLaw γ)) :
    (∫ x, fixed Φ ξ (node v x) ∂spinLaw γ) = ∫ x, moving Φ γ ξ (node v x) ∂spinLaw γ :=
  spin_transfer hΦ hγ hξ hd hp hq (fun _ hx => moving_sub Φ γ v ξ hx)

theorem move_twice (hΦ : ContDiff ℝ 2 Φ) (hγ : VerySoft γ)
    (hξ : ‖ξ‖ = 1) (hη : ‖η‖ = 1)
    (hd : Damped (fixed Φ η) v) (hd' : Damped (moving Φ γ ξ) v)
    (hp : Integrable (sample (fixed (fixed Φ η) ξ) v) (spinLaw γ))
    (hm : Integrable (sample (moving (fixed Φ η) γ ξ) v) (spinLaw γ))
    (hq : Integrable (sample (moving (moving Φ γ ξ) γ η) v) (spinLaw γ)) :
    (∫ x, fixed (fixed Φ η) ξ (node v x) ∂spinLaw γ) =
      ∫ x, moving (moving Φ γ ξ) γ η (node v x) ∂spinLaw γ := by
  have he : sample (moving (fixed Φ η) γ ξ) v =ᵐ[spinLaw γ]
      sample (fixed (moving Φ γ ξ) η) v :=
    (spinLaw_pos γ).mono fun _ hx => commutation hΦ γ ξ η (node_ne v hx)
  exact (move_once (regular_fixed hΦ η) hγ hξ hd hp hm).trans ((integral_congr_ae he).trans
    (move_once (regular_moving hΦ γ ξ) hγ hη hd' (hm.congr he) hq))

theorem field_sample_measurable (hΦ : RegularField Φ) (γ : ℝ) (v : Velocity) :
    AEStronglyMeasurable (sample Φ v) (spinLaw γ) := by
  let S := {x : Spin | 0 < x.1}
  have hs : MeasurableSet S := measurableSet_lt measurable_const measurable_fst
  have hc : ContinuousOn (sample Φ v) S := fun x hx =>
    ((hΦ _ (node_ne v (z₀ := x) hx)).continuousAt.comp
      (f := node v) (node_continuous v).continuousAt).continuousWithinAt
  have he := hc.aestronglyMeasurable (μ := spinLaw γ) hs
  rwa [Measure.restrict_eq_self_of_ae_mem (show ∀ᵐ x ∂spinLaw γ, x ∈ S from spinLaw_pos γ)] at he

theorem derivative_measurable (hΦ : RegularField Φ) (γ : ℝ) (v : Velocity) :
    AEStronglyMeasurable (fun x => fderiv ℝ Φ (node v x)) (spinLaw γ) := by
  let S := {x : Spin | 0 < x.1}
  have hs : MeasurableSet S := measurableSet_lt measurable_const measurable_fst
  have hc : ContinuousOn (fun x => fderiv ℝ Φ (node v x)) S := fun x hx =>
    (((hΦ _ (node_ne v (z₀ := x) hx)).fderiv_right (m := 0) (by norm_num)).continuousAt.comp
      (f := node v) (node_continuous v).continuousAt).continuousWithinAt
  have he := hc.aestronglyMeasurable (μ := spinLaw γ) hs
  rwa [Measure.restrict_eq_self_of_ae_mem (show ∀ᵐ x ∂spinLaw γ, x ∈ S from spinLaw_pos γ)] at he

end Transport
end Regularized
end Appendix

end FengWangKac.Boltzmann
