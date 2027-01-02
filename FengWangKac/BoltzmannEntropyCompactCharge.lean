import FengWangKac.BoltzmannEntropyCompactGain
import FengWangKac.BoltzmannRelaxationAverage
import FengWangKac.BoltzmannMaxwellWeak

/-! # Soft speed compensation for a cutoff angular increment -/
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

def cost (b' : Angular) (f : Velocity → ℝ) (x : Event) :=
  full b' 0 x * (compensation x.1 * Relaxation.mass f x)

theorem cost_mean (hb : b'.Cutoff) (hf : LogSlice f c C a A L) (hJ : moment 3 f ≤ J) :
    Expected events (cost b' f) (b'.mass * (18*J)) := by
  let g := fun p => compensation p * product f f p
  have hg : Expected volume g (18*J) := comp_mean hf hJ
  have hw := maxwell_frequency hb
  have hi := hw.source hg.integrable
  refine ⟨(full b' 0).pair.law_integrable.mp hi,?_⟩
  have hh := hw.source_integral hg.integrable
  rw [(full b' 0).pair.law_integral] at hh
  refine hh.le.trans ((integral_mono
    ?_ (hg.scale hb.mass_pos.le).integrable (fun p => ?_)).trans (hg.scale hb.mass_pos.le).le)
  · have ht := ((full b' 0).pair.law_integrable.mp hi).integral_prod_left
    simp only [integral_mul_const] at ht
    exact ht
  exact mul_le_mul_of_nonneg_right (hw.bound p)
    (mul_nonneg (comp_pos p).le (product_pos hf.density _).le)

theorem compensate_soft (hγ : VerySoft γ) (hle : ∀ c, b' c ≤ b c) (x : Event) :
    full b' 0 x ≤ compensation x.1 * full b γ x := by
  obtain ⟨p,σ⟩ := x
  by_cases hz : speed p = 0
  · simp [full,isotropic,hz]
  change full b' 0 (p,σ) ≤ compensation p * full b γ (p,σ)
  rw [full_eq hz,full_eq hz,Real.rpow_zero,one_mul,← mul_assoc]
  exact (hle _).trans (le_mul_of_one_le_left (b.nonneg _)
    (comp_lower hγ ((speed_nonneg p).lt_of_ne (Ne.symm hz))))

theorem cost_bound (hf : PositiveDensity f) (hγ : VerySoft γ) (hle : ∀ c, b' c ≤ b c)
    (hd : 0 < δ) (x : Event) :
    full b' 0 x * discrepancy f x ≤
      δ * (cost b' f x + cost b' f (reversal x)) + δ⁻¹ * paid b γ f x := by
  have h := Relaxation.flux (product_pos hf (after x)) (product_pos hf (before x))
    (δ*compensation x.1)
  have hp := mul_le_mul_of_nonneg_right (compensate_soft hγ hle x) (dissipation_positive hf x)
  have ha : full b' 0 (reversal x) = full b' 0 x := (full b' 0).reverse_eq _
  have hc := mul_pos hd (comp_pos x.1)
  apply le_of_mul_le_mul_left _ hc
  have hh := mul_le_mul_of_nonneg_left h ((full b' 0).nonneg x)
  simp only [cost,discrepancy,Relaxation.mass,before_reverse,ha,reverse_comp,paid]
  unfold LongTime.dissipationDensity at *
  rw [mul_add (δ*compensation x.1),← mul_assoc _ δ⁻¹,
    mul_right_comm δ _ δ⁻¹,mul_inv_cancel₀ hd.ne',one_mul]
  linarith only [hh,hp]

end EntropyCompact
end SpatialFloor
end FengWangKac.Boltzmann.Continuation.Viscosity
