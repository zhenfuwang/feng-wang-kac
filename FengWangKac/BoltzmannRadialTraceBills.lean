import FengWangKac.BoltzmannRadialTraceEnvelope

/-! # Absolute continuity of the limiting time budget -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace RadialTrace
open Fisher RightPeak

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ₀ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
open Partial Comparison
variable {b' : Angular} {γ₂ τ₁ Y₀ Z₀ j₀ : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {F₁ G₁ : Ω → ℝ}
variable {p₁ p₂ α₁ θ₁ J₁ K₁ M₁ q₁ h δ₁ z₁ z₂ : ℝ} {Z₁ : ℝ → ℝ}
variable {χ η₁ a₁ ℓ z₀' X₁ J₂ θ₂ ι₁ ι₂ P₁ : ℝ} {ξ₁ : Velocity}
open Partial.Smoothing
variable {P₂ : Powers γ ν₀ A}
variable {p₁' p₂' α₂ θ₂' θ₃ z'₀ z'₁ z'₂ J₀' a₂ a₃ u₁ u₂ F₀ F₂ F₃ G₀ G₂ G₃ h₂ h₃ : ℝ}
variable {U₀' : Frame} {S₀ : Shell} {x₁ : Event} {n₂ : ℕ}

def bill (S : Scheme b γ f) (φ : ℕ → ℕ) (t : ℝ) := (budget S φ t).toReal

theorem bill_finite (S : Scheme b γ f) (φ : ℕ → ℕ) :
    ∀ᵐ t ∂volume.restrict (Ioi 0), budget S φ t < ⊤ :=
  ae_lt_top (budget_meas _ _) ((budget_bound _ _).trans_lt ENNReal.ofReal_lt_top).ne

theorem bill_integrable (S : Scheme b γ f) (φ : ℕ → ℕ) :
    IntegrableOn (bill S φ) (Ioi 0) :=
  integrable_toReal_of_lintegral_ne_top (budget_meas _ _).aemeasurable
    ((budget_bound _ _).trans_lt ENNReal.ofReal_lt_top).ne

theorem window (S : Scheme b γ f) (φ : ℕ → ℕ) (hs : 0 ≤ s) (t : ℝ) :
    IntegrableOn (bill S φ) (Ioc s t) :=
  (bill_integrable S φ).mono_set fun _ hr => hs.trans_lt hr.1

theorem short (S : Scheme b γ f) (φ : ℕ → ℕ) (hT : 0 ≤ T) (he : 0 < ε) :
    ∃ d > (0:ℝ), ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T → t - s < d →
      (∫ r in Ioc s t, bill S φ r) < ε := by
  have hi (t : ℝ) (ht : 0 ≤ t) :
      IntervalIntegrable (fun r => bill S φ r) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr (window S φ le_rfl t)
  have hc := intervalIntegral.continuousOn_primitive_interval' (hi T hT) left_mem_uIcc
  rw [uIcc_of_le hT] at hc
  obtain ⟨d,hd,hw⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hc) ε he
  refine ⟨d,hd,fun s t hs hst ht hlt => ?_⟩
  have ht' := hs.trans hst
  have hb := hw t ⟨ht',ht⟩ s ⟨hs,hst.trans ht⟩ (by
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hst)]
    exact hlt)
  rw [Real.dist_eq,intervalIntegral.integral_interval_sub_left (hi _ ht') (hi _ hs),
    intervalIntegral.integral_of_le hst] at hb
  exact (le_abs_self _).trans_lt hb

end RadialTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
