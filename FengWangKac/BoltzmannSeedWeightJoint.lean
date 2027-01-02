import FengWangKac.BoltzmannSeedWeightTransfer

/-! # A data-uniform time integral for both endpoint potentials on the physical trajectory -/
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
open Fisher.LocalCap.Nested.Endpoint.Polynomial WeightedEndpoint

theorem joint (h₀ : VerySoft γ₀) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hν : ν₀ < 1) (j : ℕ) (hI : 0 < I) :
    ∃ i : ℕ, ∀ δ > (0:ℝ), ∀ N : ℝ, ∃ B > (0:ℝ),
      ∀ ⦃γ : ℝ⦄ ⦃f : Velocity → ℝ⦄ ⦃S : Scheme b γ f⦄ ⦃φ : ℕ → ℕ⦄ ⦃u : ℝ → Velocity → ℝ⦄,
      γ₀ ≤ γ → information f ≤ I → moment 2 f ≤ I → moment (2*(i+6)) f ≤ N → S.Limit φ u →
      ∃ H : ℝ → ℝ, Measurable H ∧ (∀ t, 0 < H t) ∧
        (∀ s t, δ ≤ s → s ≤ t → Expected (volume.restrict (Ioc s t)) H (B*(1+(t-s)))) ∧
        ∀ᵐ t ∂volume.restrict (Ioi δ), ∀ x,
          Expected volume (WeightedEndpoint.gradientCost j (canonical (u t)) x ν₀) (H t) ∧
          Expected volume (potential j (u t) x (2+ν₀)) (H t) := by
  obtain ⟨i,hi⟩ := transfer h₀ hb hν j hI
  obtain ⟨k,hk⟩ := major_intervals h₀ hb j
  refine ⟨max i k,fun δ hδ N => ?_⟩
  obtain ⟨R,hR,hr⟩ := hi δ hδ N
  obtain ⟨K,hK,hm⟩ := hk I hI δ hδ N
  refine ⟨R*K,by positivity,?_⟩
  intro γ f S φ u hγ hi he hn hl
  have hx := hr hγ hi he (initial_mono S hn (le_max_left _ _)) hl
  refine ⟨fun t => R*WeightedEndpoint.major j S φ t,
    (major_measurable _ _ _).const_mul _,fun t => mul_pos hR (major_pos _ _ _ _),?_,?_⟩
  · intro s t hs hst
    have h := hm S hγ hi he (initial_mono S hn (le_max_right _ _)) hl.strict s t hs hst
    refine ⟨h.integrable.const_mul _,?_⟩
    rw [integral_const_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left h.2 hR.le
  have hh (m : ℕ) : ∀ᵐ t ∂volume, t ∈ Ioc (0:ℝ) m → limitCost (j+21) S φ t ≠ ⊤ :=
    (ae_restrict_iff' measurableSet_Ioc).mp (finite_cost _ S φ (Nat.cast_nonneg m))
  filter_upwards [ae_restrict_mem measurableSet_Ioi,ae_restrict_of_ae (ae_all_iff.mpr hh)]
    with t ht hh'
  obtain ⟨m,hm⟩ := exists_nat_ge t
  exact hx t (le_of_lt ht) (hh' m ⟨hδ.trans ht,hm⟩)

end WeightedSeed
end SpatialFloor
end FengWangKac.Boltzmann.Continuation.Viscosity
