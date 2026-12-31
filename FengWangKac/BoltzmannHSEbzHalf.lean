import FengWangKac.BoltzmannHSEbzIterate

/-! # Universal local Hölder exponents at the endpoint γ + 2ν = −2 -/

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

variable {F₀ : Velocity → ℝ} {U : Frame}

open scoped NNReal
variable {Q Y₀ V₀ R₁ N₀ : ℝ → ℝ} {k₀ : ℝ≥0} {α₀ ρ₁ δ₁ ε₁ η₀ a₁ b₀ b₁ : ℝ}


namespace Interior


namespace Bootstrap

variable {j j₀ : Direction → ℝ}

open scoped Classical
/-- Every physical viscosity limit at the endpoint has a common representative
that is locally Hölder of spatial order one half and temporal order one seventh
on every compact velocity ball, over an open set of positive times of full
measure depending on the ball. -/
theorem half (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hu : ν₀ < 1/2) (hγ : γ = -2-2*ν₀) :
    ∃ g : ℝ → Velocity → ℝ, (∀ a ≥ (0:ℝ), g a =ᵐ[volume] u a) ∧
      ∀ X ≥ (0:ℝ), ∃ U : Set ℝ, IsOpen U ∧ U ⊆ Ioi 0 ∧
        (∀ᵐ a ∂volume.restrict (Ioi (0:ℝ)), a ∈ U) ∧
        (∀ a ∈ U, ∀ x, ‖x‖ < X → ContinuousAt (Function.uncurry g) (a,x)) ∧
        ∀ a ∈ U, ∃ s τ : ℝ, a ∈ Ioo s τ ∧ ∃ M ≥ (1:ℝ),
          (∀ z ∈ Icc s τ, ∀ x, ‖x‖ ≤ X → g z x ∈ Icc 0 M) ∧
          ∀ z ∈ Icc s τ, ∀ w ∈ Icc s τ, ∀ x, ‖x‖ ≤ X → ∀ y, ‖y‖ ≤ X →
            |g z x-g w y| ≤ M * max (‖x-y‖^((1:ℝ)/2)) (|z-w|^((1:ℝ)/7)) := by
  let δ := (1:ℝ)/2
  have hd : 0 < δ := by unfold δ; norm_num
  refine ⟨fun a => value (u a),fun a ha => value_ae (hl.density a ha),?_⟩
  intro X hX
  refine ⟨RegularTimes u X δ,regular_open _ _ _,regular_pos _ _ _,half_ae hl hb hu hγ hX,
    fun a ha x hx => joint_continuous ha hd hx,?_⟩
  rintro a ⟨s,τ,_,ha,M,hM,hp⟩
  rw [show (1:ℝ)/7 = δ/(3+δ) by unfold δ; norm_num]
  exact ⟨s,τ,ha,M,hM,hp.1,fun _ hz _ hw _ hx _ hy => hp.holder hd hz hw hx hy⟩

end Bootstrap
end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
