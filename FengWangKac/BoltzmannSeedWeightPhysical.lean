import FengWangKac.BoltzmannSeedWeightCreation

/-! # Delayed polynomial Fisher bounds for every physical viscosity limit -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace SpatialFloor
open Fisher.LocalCap
open Sharp.Rosenthal Spread Decay Partial Appendix.Regularized

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {Q N₀ R₀' H₀ θ₀' ξ₀ V E E₀ F₁ G₀ U₀ : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {L₀ A₁ J₀ P₁ Y₀ b₁ u₀ H₁ H₂ H₃ δ₁ : ℝ}
variable {d₂ d₃ j₁ k₁ μ₁ μ₂ e₁ e₂ e₃ p₁ p₂ p₃ z₁ z₂ r₁ : ℝ}

variable {X₁ ν₁ Y₁ D₁ : ℝ}
namespace WeightedSeed
open Relaxation Seed Fisher Fisher.PowerWeight
variable {b' : Angular} {j₀ k₀ i₀ : ℕ}

open PolynomialLimit

theorem law_le (S : Scheme b γ f) (n : ℕ) (α : ℝ) (x : Pair × Direction) :
    full b α x ≤ full (S.law n) α x := by
  rw [(S.adds n).rate_eq]
  exact le_add_of_nonneg_right (mul_nonneg (S.range n).1.le ((full S.extra _).nonneg _))

theorem paths (h₀ : VerySoft γ₀) (hb : PowerAngles b β ν₀ (π/2) l D) (j : ℕ) :
    ∃ k : ℕ, ∀ I > (0:ℝ), ∀ δ > (0:ℝ), ∀ N : ℝ, ∃ P > (0:ℝ),
      ∀ ⦃γ : ℝ⦄ ⦃f : Velocity → ℝ⦄ (S : Scheme b γ f),
      γ₀ ≤ γ → information f ≤ I → moment 2 f ≤ I → moment (2*(k+6)) f ≤ N →
      ∀ᶠ n in atTop, ∀ t ≥ δ, info j (S.path n t) ≤ P := by
  obtain ⟨k,hk⟩ := creation h₀ hb j
  refine ⟨k,fun I hI δ hδ N => ?_⟩
  obtain ⟨P,hP,h⟩ := hk I hI δ hδ N
  refine ⟨P,hP,?_⟩
  intro γ f S hγ hi he hm
  filter_upwards [Seed.eventual S hb] with n hn
  intro t ht
  obtain ⟨_,_,_,_,_,hu⟩ := S.regular n t (hδ.le.trans ht)
  exact h hn ⟨hγ.trans (exponent_range S.below n).1.le,(S.kinetic n).2⟩ (law_le S n _)
    (S.gap n) (Scheme.square γ n) hu (by rwa [S.initial]) (by rwa [S.initial])
    (by rwa [S.initial]) t ⟨ht,le_rfl⟩

theorem physical (h₀ : VerySoft γ₀) (hb : PowerAngles b β ν₀ (π/2) l D) (j : ℕ) :
    ∃ k : ℕ, ∀ I > (0:ℝ), ∀ δ > (0:ℝ), ∀ N : ℝ, ∃ P > (0:ℝ),
      ∀ ⦃γ : ℝ⦄ ⦃f : Velocity → ℝ⦄ ⦃S : Scheme b γ f⦄ ⦃φ : ℕ → ℕ⦄ ⦃u : ℝ → Velocity → ℝ⦄,
      γ₀ ≤ γ → information f ≤ I → moment 2 f ≤ I → moment (2*(k+6)) f ≤ N → S.Limit φ u →
      ∀ t ≥ δ, Expected volume (fun v => bracket v^(2*(j+1))*‖canonical (u t) v‖^2) P := by
  obtain ⟨k,hk⟩ := paths h₀ hb j
  refine ⟨k,fun I hI δ hδ N => ?_⟩
  obtain ⟨P,hP,h⟩ := hk I hI δ hδ N
  refine ⟨P,hP,?_⟩
  intro γ f S φ u hγ hi he hm hl t ht
  have ht' := hδ.le.trans ht
  have ha := hl.strict.tendsto_atTop.eventually (h S hγ hi he hm)
  have hh := (information_lsc j hl ht').trans (liminf_le_of_frequently_le
    (ha.frequently.mono fun _ hn => ENNReal.ofReal_le_ofReal (hn t ht)))
  have hg := (hl.canonical_slice ht').measurable
  have hu : Measurable (PolynomialLimit.multiplier j • canonical (u t)) :=
    (PolynomialLimit.measurable j).smul hg
  simpa only [PolynomialLimit.identity] using WeightedLimit.expected_square hu hP.le hh

end WeightedSeed
end SpatialFloor
end FengWangKac.Boltzmann.Continuation.Viscosity
