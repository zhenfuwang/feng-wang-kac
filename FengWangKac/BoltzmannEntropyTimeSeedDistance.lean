import FengWangKac.BoltzmannEntropyTimeSeedPair

/-! # Converting a weak slope test and entropy decay into a square distance bound -/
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
namespace EntropySeed
open Relaxation EntropyCompact Comparison
open Appendix.ClassicalUpgrade Fluctuation
open scoped ComplexConjugate
variable {μ ρ' μ' : Measure Velocity} {ζ ξ' ξ₁ : Velocity} {b' : Angular} {E₁ E₂ J₁ : ℝ}

theorem distance (hf : LogSlice f c C a A L) (hg : LogSlice g c C a A L)
    (hf' : ∀ v, f v ≤ M) (hg' : ∀ v, g v ≤ M)
    (hJ : Relaxation.moment 4 g ≤ J) (hd : 0 < δ)
    (hε : Expected volume (fun v => |blur r f v - f v|) ε)
    (he : boltzmannEntropy g ≤ boltzmannEntropy f)
    (hψ : ψ = fun v => slope δ (blur r f v)) (hp : QuadraticTest ψ K)
    (ht : |(∫ v, ψ v*g v) - ∫ v, ψ v*f v| ≤ η) :
    Expected volume (fun v => (g v - f v)^2)
      (4*M * (η + 2*√δ*rootPrice J + (2*M*δ⁻¹)*ε)) := by
  have hM := (hf.density.pos 0).trans_le (hf' 0)
  have h : Expected volume
      (fun v => log (g v)*g v - log (f v)*f v - (ψ v*g v - ψ v*f v)) η := by
    have hi := LongTime.entropy_integrable hg
    have hj := LongTime.entropy_integrable hf
    have hi' := hp.integrable hg
    have hj' := hp.integrable hf
    have ha : Integrable (fun v => log (g v)*g v-log (f v)*f v) := hi.sub hj
    have hb : Integrable (fun v => ψ v*g v-ψ v*f v) := hi'.sub hj'
    refine ⟨ha.sub hb,?_⟩
    rw [integral_sub ha hb,integral_sub hi hj,integral_sub hi' hj']
    unfold boltzmannEntropy at he
    linarith only [he,(abs_le.mp ht).1]
  have h₁ := (EntropyCompact.root hg hJ).scale (by positivity : 0 ≤ 2*√δ)
  have h₂ := hε.scale (by positivity : 0 ≤ 2*M*δ⁻¹)
  have h₃ := (((h.add h₁).add h₂).scale (by positivity : 0 ≤ 4*M))
  refine h₃.mono ((hg.continuous.sub hf.continuous).pow 2).measurable
    (fun _ => sq_nonneg _) (fun v => ?_)
  rw [hψ]
  exact compare (hf.density.pos v) (hg.density.pos v) (hf' v) (hg' v) hd (blur r f v)

end EntropySeed
end SpatialFloor
end FengWangKac.Boltzmann.Continuation.Viscosity
