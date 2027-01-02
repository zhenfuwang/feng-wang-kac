import FengWangKac.BoltzmannEntropyCompactCap

/-! # A frequency ball estimate by integrating first over angles -/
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
namespace EntropyCompact
open Relaxation
open scoped ComplexConjugate
variable {μ ρ' μ' : Measure Velocity} {ζ ξ' ξ₁ : Velocity} {b' : Angular} {E₁ E₂ J₁ : ℝ}

def tube (ζ : Velocity) (r : ℝ) (ψ : Velocity → ℝ) (σ : Direction) :=
  (closedBall (splitFreq ζ σ).2 r).indicator ψ

theorem incidence [IsFiniteMeasure μ] (hb : b.Cutoff)
    (hJ : Expected volume (energy μ) J) (hε : 0 ≤ ε)
    (hh : ∀ x, (angleLaw b e).real (hits ζ r x) ≤ ε) :
    Expected (angleLaw b e) (fun σ => ∫ x, tube ζ r (energy μ) σ x) (ε*J) := by
  letI := angleLaw_prob hb e
  let G := tube ζ r (energy μ)
  have hi : Integrable (Function.uncurry G) ((angleLaw b e).prod volume) := by
    let W := {p : Direction × Velocity | dist p.2 (splitFreq ζ p.1).2 ≤ r}
    have hw : MeasurableSet W := measurableSet_le
      (continuous_snd.dist ((split_continuous ζ).snd.comp continuous_fst)).measurable
      measurable_const
    have he : Function.uncurry G = W.indicator (fun p => energy μ p.2) := by
      ext p
      simp [G,tube,Function.uncurry,W,indicator,mem_closedBall]
    rw [he]
    exact (hJ.integrable.comp_snd _).indicator hw
  refine ⟨hi.integral_prod_left,?_⟩
  rw [integral_integral_swap hi]
  refine (integral_mono hi.swap.integral_prod_left (hJ.scale hε).integrable (fun x => ?_)).trans
    (hJ.scale hε).le
  have he : (fun σ => G σ x) = (hits ζ r x).indicator (fun _ => energy μ x) := by
    ext σ
    simp [G,tube,hits,indicator]
  change (∫ σ, G σ x ∂angleLaw b e) ≤ _
  rw [he,integral_indicator (hits_meas _ _ _),setIntegral_const,smul_eq_mul]
  exact mul_le_mul_of_nonneg_right (hh x) (energy_nn _ _)

end EntropyCompact
end SpatialFloor
end FengWangKac.Boltzmann.Continuation.Viscosity
