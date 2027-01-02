import FengWangKac.BoltzmannEntropyCompactFilter

/-! # A Fourier square integral estimate from an upper density bound -/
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

theorem energy_nn (μ : Measure Velocity) (ζ : Velocity) : 0 ≤ energy μ ζ :=
  sq_nonneg _

theorem damped (hf : PositiveDensity f) (hu : ∀ v, f v ≤ M) (ha : 0 < a) :
    Expected volume (fun ζ => energy (velocityLaw f) ζ * filterWeight a ζ) (M/factor) := by
  haveI := velocityLaw_prob hf
  have hi : Integrable (energy (velocityLaw f)) (thermalLaw (inv_pos.mpr ha)) := by
    refine Integrable.of_bound energy_cont.aestronglyMeasurable 1 (ae_of_all _ fun ζ => ?_)
    rw [Real.norm_of_nonneg (energy_nn _ _)]
    exact energy_one _
  obtain ⟨h₁,h₂⟩ := filter_int ha hi
  refine ⟨h₁,?_⟩
  rw [le_div_iff₀' factor_pos,h₂]
  unfold energy
  rw [← diagonal ha]
  have hh : Integrable (blur a f) (velocityLaw f) :=
    Integrable.of_bound (blur_continuous hf ha).aestronglyMeasurable _
      (ae_of_all _ (blur_bound hf ha))
  exact (integral_mono hh (integrable_const M) (blur_cap hf hu ha)).trans_eq (by simp)

/-- No assumption on derivatives or a lower bound of the density is needed. -/
theorem square_integral (hf : PositiveDensity f) (hu : ∀ v, f v ≤ M) :
    Expected volume (energy (velocityLaw f)) (M/factor) := by
  haveI := velocityLaw_prob hf
  let F := energy (velocityLaw f)
  let δ := fun n : ℕ => 1/((n:ℝ)+1)
  let P := fun (n : ℕ) ζ => F ζ * filterWeight (δ n) ζ
  have hc : Continuous F := energy_cont
  have hv : Varying volume P F := by
    refine ⟨fun n => hc.measurable.mul (by unfold filterWeight; fun_prop),hc.measurable,
      ae_of_all _ fun ζ => ?_⟩
    have ht : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [P,filterWeight,zero_div,neg_zero,zero_mul,exp_zero,mul_one] using
      (tendsto_const_nhds (x := F ζ)).mul (Real.continuous_exp.continuousAt.tendsto.comp
        ((ht.div_const 2).neg.mul_const (‖ζ‖^2)))
  exact hv.expect (energy_nn _) (fun _ _ => mul_nonneg (energy_nn _ _) (exp_pos _).le)
    (fun n => damped hf hu (by unfold δ; positivity))

end EntropyCompact
end SpatialFloor
end FengWangKac.Boltzmann.Continuation.Viscosity
