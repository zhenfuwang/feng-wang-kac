import FengWangKac.BoltzmannTransverseMassKernel

/-! # Duality with sections of a velocity strip -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace LocalMass.Transverse
open Fisher.LocalCap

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
variable {Ω Ω' : Set Velocity} {u₁ u₂ e₁' e₂' : Velocity} {a₂ b₂ c₂ h₃ : ℝ}
variable {G₁ G₂ G₃ : ℝ} {μ : Measure Velocity}

theorem Source.pair (h : Source g x)
    (hf : Integrable f) (hfm : Measurable f) (R a : ℝ) :
    Integrable (fun w => g w * (∫ z in strip (incoming (x,w):Velocity) R a, f z)) ∧
    (∫ z, f z * average g x R a z) =
      ∫ w, g w * (∫ z in strip (incoming (x,w):Velocity) R a, f z) := by
  let F := fun w z => f z * (g w * incidence x R a w z)
  have hm : Measurable (Function.uncurry F) :=
    (hfm.comp measurable_snd).mul ((h.measurable.comp measurable_fst).mul (inc_meas x R a))
  have hi : Integrable (Function.uncurry F) (volume.prod volume) := by
    refine (h.mass.integrable.mul_prod hf.norm).mono' hm.aestronglyMeasurable
      (ae_of_all _ fun p => ?_)
    change ‖f p.2 * (g p.1 * incidence x R a p.1 p.2)‖ ≤ g p.1 * ‖f p.2‖
    have hp := inc_mem x R a p.1 p.2
    rw [norm_mul,Real.norm_of_nonneg (mul_nonneg (h.nonneg _) hp.1),mul_comm]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (h.nonneg _) hp.2) (norm_nonneg _)
  have h₁ (w) : (∫ z, F w z) =
      g w * (∫ z in strip (incoming (x,w):Velocity) R a, f z) := by
    rw [← integral_indicator (strip_meas _ _ _),← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    by_cases hz : z ∈ strip (incoming (x,w):Velocity) R a
    · simp [F,incidence,hz,mul_comm]
    simp [F,incidence,hz]
  have h₂ (z) : (∫ w, F w z) = f z * average g x R a z := integral_const_mul _ _
  refine ⟨hi.integral_prod_left.congr (ae_of_all _ h₁),?_⟩
  have h₃ := integral_integral_swap (f := F) hi
  simpa only [h₁,h₂] using h₃.symm

theorem Distribution.pair (h : Distribution g x D B j ρ)
    (hf : Integrable f) (hfm : Measurable f) (R a : ℝ) :
    Integrable (fun w => g w * (∫ z in strip (incoming (x,w):Velocity) R a, f z)) ∧
    (∫ z, f z * average g x R a z) =
      ∫ w, g w * (∫ z in strip (incoming (x,w):Velocity) R a, f z) :=
  h.source.pair hf hfm R a

end LocalMass.Transverse
end FengWangKac.Boltzmann.Continuation.Viscosity
