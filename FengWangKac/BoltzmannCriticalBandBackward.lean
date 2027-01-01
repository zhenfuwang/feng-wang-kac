import FengWangKac.BoltzmannCriticalBandParameters

/-! # Backward control requiring a derivative estimate only above the target -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace LocalMass.Kato.InteriorTrace
open Frozen Fisher.LocalCap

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
namespace CriticalBand
variable {η₁ η₂ D₁ D₂ N₁ N₂ P₂ X₂ W₂ U₂ μ₂ q₁ q₂ s₁ s₂ r₂ r₃ a₂ a₃ b₁' c₁ c₂ e₂ e₄ : ℝ}
open LocalMass.Interior

open scoped NNReal

theorem backward {V : ℝ → ℝ} {k₀ : ℝ≥0} (hst : s ≤ t)
    (hv : LipschitzOnWith k₀ V (Icc s t)) (hd : 0 ≤ d) (hz : 0 ≤ Z)
    (hslow : d*(t-s) ≤ 1/2)
    (he : ∀ᵐ a ∂volume.restrict (Ioc s t), Z ≤ V a → -deriv V a ≤ d*V a)
    (hi : V t ≤ Z) : ∀ a ∈ Icc s t, V a ≤ 2*Z := by
  obtain ⟨x,hx,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hst) hv.continuousOn
  intro a ha
  refine (hmax ha).trans ?_
  rcases le_total (V x) Z with h|h
  · linarith
  let E := {z ∈ Icc x t | V z ≤ Z}
  have hv' := hv.mono (Icc_subset_Icc hx.1 (le_refl t))
  have hc : IsCompact E := isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.isClosed_le hv'.continuousOn continuousOn_const) (fun _ h => h.1)
  obtain ⟨b,hb,hmin⟩ := hc.exists_isMinOn ⟨t,⟨hx.2,le_rfl⟩,hi⟩ continuous_id.continuousOn
  have he' : ∀ᵐ z ∂volume.restrict (Ioc x b), -deriv V z ≤ d * V x := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    have hsub : Ioo x b ⊆ Ioc s t := fun z hz' =>
      ⟨hx.1.trans_lt hz'.1,hz'.2.le.trans hb.1.2⟩
    filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) he,
      ae_restrict_mem measurableSet_Ioo] with z hh hz'
    have h₁ := hsub hz'
    have h₂ : Z ≤ V z := le_of_not_gt fun ht => hz'.2.not_ge
      (hmin (show z ∈ E from ⟨⟨hz'.1.le,h₁.2⟩,ht.le⟩))
    exact (hh h₂).trans (mul_le_mul_of_nonneg_left (hmax (Ioc_subset_Icc_self h₁)) hd)
  have h₃ := CapMass.backward_step hb.1.1 (hv.mono (Icc_subset_Icc hx.1 hb.1.2)) he'
  have h₄ := (mul_le_mul_of_nonneg_left (sub_le_sub hb.1.2 hx.1) hd).trans hslow
  linarith only [h₃,mul_le_mul_of_nonneg_right h₄ (hz.trans h),hb.2]

end CriticalBand
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
