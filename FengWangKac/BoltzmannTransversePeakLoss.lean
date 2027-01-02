import FengWangKac.BoltzmannTransversePeakQuadrature
import FengWangKac.BoltzmannFarDecayPeak

/-! # Controlling the loss by the most singular exponent in a fixed band -/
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
namespace Peak
open Morrey
variable {j₀ : ℕ} {i₁ i₂ i₃ i₄ : Fin n} {θ : Fin n → ℝ}
variable {ξ₀' : Spin} {w₀ : Frame} {u₃ : ℝ → ℝ} {X₁ V₀ W₀ U₁ Y₁ c₁ a₁ : ℝ}
open Kato.InteriorTrace Frozen Frozen.Portion SharpCooling Relaxation Partial
variable {k₀ : ℝ} {n₂ : ℕ}

theorem expected_loss (hγ : VerySoft γ) (hf : LogSlice f c C a A L)
    (hm : ∀ w, f w ≤ f v) :
    Expected volume (fun z => ‖z‖^γ * f (v-z)) (loss γ f v) := by
  have hd : Decay.Background f (f v) :=
    ⟨hf.continuous,fun w => (hf.density.pos w).le,hm,hf.density.integrable,hf.density.mass.le⟩
  have hh : Measurable (fun z => f (v-z)) := hf.continuous.measurable.comp
    (measurable_const.sub measurable_id)
  apply (powerLaw_expected (γ := γ) (F := fun z => f (v-z))).mp
  exact ⟨((spinLaw_preserving γ 0).integrable_comp hh.aestronglyMeasurable).mp
    (hd.partner_int hγ v),(integral_preserving (spinLaw_preserving γ 0) hh.aestronglyMeasurable).symm.le⟩

theorem compare_loss (h₀ : VerySoft γ₀) (hγ : VerySoft γ) (h : γ₀ ≤ γ)
    (hf : LogSlice f c C a A L) (hm : ∀ w, f w ≤ f v) :
    loss γ f v ≤ loss γ₀ f v + 1 := by
  have hi := expected_loss h₀ hf hm
  have hj := expected_loss hγ hf hm
  have hh : Measurable (fun z => f (v-z)) := hf.continuous.measurable.comp
    (measurable_const.sub measurable_id)
  have hk : Expected volume (fun z => f (v-z)) 1 :=
    ⟨(integrable_comp_sub_left _ v).mpr hf.density.integrable,
      by rw [integral_sub_left_eq_self,hf.density.mass]⟩
  have hs : Expected volume (fun z => ‖z‖^γ * f (v-z)) (loss γ₀ f v + 1) := by
    refine ⟨hj.integrable,(integral_mono hj.integrable (hi.add hk).integrable ?_).trans
      (hi.add hk).le⟩
    intro z
    have hp := hf.density.pos (v-z)
    simp only
    by_cases hz : ‖z‖ = 0
    · rw [hz,Real.zero_rpow (by linarith [hγ.2] : γ ≠ 0),zero_mul]
      positivity
    rcases le_total ‖z‖ 1 with ht|ht
    · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)) ht h) hp.le)
        hp.le
    exact le_add_of_nonneg_of_le (by positivity)
      (mul_le_of_le_one_left hp.le (Real.rpow_le_one_of_one_le_of_nonpos ht (by linarith [hγ.2])))
  exact (spinLaw_expected γ 0 hh (powerLaw_expected.mpr hs)).le

end Peak
end LocalMass.Transverse
end FengWangKac.Boltzmann.Continuation.Viscosity
