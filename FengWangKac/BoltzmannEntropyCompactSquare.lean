import FengWangKac.BoltzmannEntropyCompactApproximation

/-! # Uniform square translation continuity at bounded entropy production -/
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

theorem shift_square (hf : LogSlice f c C a A L) (hu : ∀ v, f v ≤ M)
    (h : (∫ v, f v ∂velocityLaw f) - ∫ v, f (v-z) ∂velocityLaw f ≤ ε) :
    Expected volume (fun v => (f (v-z) - f v)^2) (2*ε) := by
  have hh (v) : ‖f v‖ ≤ M := by rw [Real.norm_of_nonneg (hf.density.pos _).le]; exact hu _
  have hi := hf.density.integrable.bdd_mul hf.continuous.aestronglyMeasurable ⟨M,hh⟩
  have hj := hi.comp_sub_right z
  have hk := hf.density.integrable.bdd_mul
    (hf.continuous.comp (continuous_id.sub (continuous_const (y := z)))).aestronglyMeasurable
    ⟨M,fun _ => hh _⟩
  have hl : Integrable (fun v => f (v-z)*f v) := hk
  have hm : Integrable (fun v => f (v-z)*f (v-z)) := hj
  have he : (fun v => (f (v-z)-f v)^2) =
      fun v => (f (v-z)*f (v-z) + f v*f v) - 2*(f (v-z)*f v) := funext fun v => by ring
  rw [he]
  refine ⟨(hm.add hi).sub (hl.const_mul _),?_⟩
  have hsum : Integrable (fun v => f (v-z)*f (v-z) + f v*f v) := hm.add hi
  rw [integral_sub hsum (hl.const_mul _),integral_add hm hi,integral_const_mul,
    integral_sub_right_eq_self (fun v => f v*f v) z]
  rw [velocityLaw_integral hf.density,velocityLaw_integral hf.density] at h
  linarith only [h]

theorem square (hb : PowerAngles b β ν₀ (π/2) l D) (I J K : ℝ)
    (hM : 0 < M) (hε : 0 < ε) :
    ∃ r > (0:ℝ), ∀ ⦃f : Velocity → ℝ⦄ ⦃γ c C a A L : ℝ⦄, LogSlice f c C a A L →
      VerySoft γ → (∀ v, f v ≤ M) → moment 2 f ≤ I → moment 3 f ≤ J →
      dissipationRate b γ f ≤ K → ∀ z : Velocity, ‖z‖ ≤ r →
        Expected volume (fun v => (f (v-z)-f v)^2) ε := by
  have he : 0 < ε/6 := by positivity
  obtain ⟨b',hc,hd,h⟩ := bounded_approx hb J K hM he
  obtain ⟨r,hr,h'⟩ := gain_translation hc hd I M he
  refine ⟨r,hr,?_⟩
  intro f γ c C a A L hf hγ hu hi hj hk z hz
  have hh (v) : ‖f v‖ ≤ M := by rw [Real.norm_of_nonneg (hf.density.pos _).le]; exact hu _
  have h₁ := abs_le.mp (h hf hγ hj hk f hf.continuous.measurable hh)
  have h₂ := abs_le.mp (h hf hγ hj hk (fun v => f (v-z))
    (hf.continuous.measurable.comp (measurable_id.sub measurable_const)) (fun _ => hh _))
  have h₃ := abs_le.mp (h' hf hu hi z hz)
  exact (shift_square (z := z) (ε := ε/2) hf hu (by linarith only [h₁,h₂,h₃])).trans
    (by linarith)

end EntropyCompact
end SpatialFloor
end FengWangKac.Boltzmann.Continuation.Viscosity
