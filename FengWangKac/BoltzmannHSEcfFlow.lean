import FengWangKac.BoltzmannHSEcfRepresentative

/-! # Local classical time evolution for viscosity solutions at γ + 2ν = −2 -/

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

namespace Flow
/-- On each velocity compact, an open full-measure set of positive times
supports the pointwise time derivative and a Hölder-continuous representative
of the strong collision operator. The collision representative is selected
by local cone averages, which agree with the raw integral almost everywhere
on every time slice. -/
theorem regular_flow (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hu : ν₀ < 1/2) (hγ : γ = -2-2*ν₀) :
    let η := 1/2-ν₀
    ∃ g q : ℝ → Velocity → ℝ,
      (∀ a ≥ (0:ℝ), g a =ᵐ[volume] u a ∧
        q a = value (Boltzmann.Q (full b γ) (g a) (g a)) ∧
        q a =ᵐ[volume] Boltzmann.Q (full b γ) (g a) (g a)) ∧
      ∀ X ≥ (0:ℝ), ∃ U : Set ℝ, IsOpen U ∧ U ⊆ Ioi 0 ∧
        (∀ᵐ a ∂volume.restrict (Ioi (0:ℝ)), a ∈ U) ∧
        ∀ a ∈ U, ∃ s τ : ℝ, a ∈ Ioo s τ ∧ ∃ m > (0:ℝ), ∃ K ≥ (1:ℝ),
          (∀ z ∈ Ioo s τ, ∀ x, ‖x‖ ≤ X → g z x ∈ Icc m K ∧ |q z x| ≤ K) ∧
          (∀ z ∈ Ioo s τ, ∀ x, ‖x‖ ≤ X → HasDerivAt (fun c => g c x) (q z x) z) ∧
          ∀ z ∈ Ioo s τ, ∀ c ∈ Ioo s τ, ∀ x, ‖x‖ ≤ X → ∀ y, ‖y‖ ≤ X →
            |g z x-g c y| ≤ K * (‖x-y‖^((1:ℝ)/2) + |z-c|) ∧
            |q z x-q c y| ≤ K * max (‖x-y‖^η) (|z-c|^((1-ν₀)*η/(3+η))) := by
  intro η
  refine ⟨fun a => value (u a),fun a => value (flux b γ (u a)),
    fun _ ha => representative hl ha,?_⟩
  intro X hX
  refine ⟨RegularTimes u (X+7) (1/2),regular_open _ _ _,regular_pos _ _ _,
    half_ae hl hb hu hγ (by linarith : 0 ≤ X+7),?_⟩
  rintro a ⟨s,τ,hs,ha,C,hC,hp⟩
  obtain ⟨m,hm,K,hK,he⟩ := cylinder hl hb hu hγ hX hs (hs.trans (ha.1.trans ha.2).le)
    ⟨hu,le_rfl⟩ hp hC
  exact ⟨s,τ,ha,m,hm,K,hK,he.bounds,he.time,he.continuity⟩

end Flow
end Bootstrap
end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
