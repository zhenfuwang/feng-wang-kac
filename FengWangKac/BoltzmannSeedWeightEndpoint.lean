import FengWangKac.BoltzmannSeedWeightMajor

/-! # Simultaneous bounds for the two endpoint potentials with common constants -/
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

theorem endpoint_paths (h₀ : VerySoft γ₀) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hν : ν₀ < 1) (j : ℕ) (hI : 0 < I) :
    ∃ i : ℕ, ∀ δ > (0:ℝ), ∀ N : ℝ, ∃ R > (0:ℝ),
      ∀ ⦃γ : ℝ⦄ ⦃f : Velocity → ℝ⦄ (S : Scheme b γ f),
      γ₀ ≤ γ → information f ≤ I → moment 2 f ≤ I → moment (2*(i+6)) f ≤ N →
      ∀ᶠ n in atTop, ∀ t ≥ δ, ∀ x,
        Expected volume (potential j (FisherAt (S.path n t)) x ν₀)
          (R*(1+PolynomialLimit.dissipation (j+21) S n t)) ∧
        Expected volume (potential j (S.path n t) x (2+ν₀))
          (R*(1+PolynomialLimit.dissipation (j+21) S n t)) := by
  obtain ⟨k,h⟩ := endpoint j hb hν I (sobolevFactor^6*(I/4)^3)
  obtain ⟨i,hi⟩ := control h₀ hb k (j+1)
  refine ⟨i,fun δ hδ N => ?_⟩
  obtain ⟨P,hP,hp⟩ := hi I hI δ hδ N
  obtain ⟨R,hR,hr⟩ := h P hP P hP
  refine ⟨R,hR,?_⟩
  intro γ f S hγ hi he hm
  filter_upwards [hp S hγ hi he hm] with n hn
  intro t ht x
  have ht₀ := hδ.le.trans ht
  obtain ⟨_,_,_,_,_,hu⟩ := S.regular n t ht₀
  have hs := hu.slice t (right_mem_Icc.mpr ht₀)
  have h₁ := energy_conserved hs hu.initial
    (LongTime.moments hu (S.first_law n).folded (S.kinetic n) (right_mem_Icc.mpr ht₀))
  rw [S.initial] at h₁
  have h₂ : Expected volume (Relaxation.weight 2 (S.path n t)) I :=
    ⟨Relaxation.weight_int hs (by decide),h₁.le.trans he⟩
  have h₃ : Expected volume (Relaxation.weight (j+1) (S.path n t)) P :=
    ⟨Relaxation.weight_int hs (Nat.succ_pos _),(hn t ht).2 _ le_rfl⟩
  have hd := dominates (j+21) hs (S.kinetic n) hb.folded (Partial.Dominates.of_scheme S n)
  obtain ⟨ha,hb'⟩ := hr (S.kinetic n) hs h₂ ((S.cubic n ht₀).trans (Uniform.cubic_cap hi))
    ((S.information n ht₀).trans hi) (hn t ht).1 h₃ x
  have he' := mul_le_mul_of_nonneg_left (add_le_add (le_refl (1:ℝ)) hd) hR.le
  exact ⟨ha.trans he',hb'.trans he'⟩

end WeightedSeed
end SpatialFloor
end FengWangKac.Boltzmann.Continuation.Viscosity
