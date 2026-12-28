import FengWangKac.BoltzmannContinuationLocal

/-! # Weighted upper bound for the spin collision frequency -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w z : Velocity}
variable {P : Velocity →L[ℝ] Velocity →L[ℝ] ℝ}
variable {ι : Type*} {b : Angular} {β : ℝ → ℝ}
variable {u q : ℝ → Velocity → ℝ} {h : Velocity → ℝ}
variable {x y p : Velocity} {L' C' A' a' c' K' α θ Λ U : ℝ}
variable {seq seq' : ℕ → Velocity → ℝ} {H : ℝ → ℝ} {times : ℕ → ℝ}
variable {n k j : ℕ} {p₀ p₁ p₂ : Pair} {σ : Direction} {W : Rate} {e : Direction}
variable {X Y x₀ x₁ x₂ y₀ y₁ y₂ z₀ z₁ s₀ s₁ m q₀ a₀ b₀ d₀ : ℝ} {x₃ : Spin}
variable {F G : Pair → ℝ} {H₀ : Event → ℝ} {S : Set Velocity} {μ : Measure Velocity}
variable {t ρ η κ μ₀ χ ζ τ₀ θ₀ θ₁ a₁ δ₀ δ₁ e₀ e₁ : ℝ}

def loss (γ : ℝ) (f : Velocity → ℝ) (v : Velocity) :=
  ∫ x, f (partner v x) ∂spinLaw γ

def localCost (κ K : ℝ) := 8 * (K + ∫ z, localPower κ z)

theorem Scales.loss (E : Scales γ ν₀) (hγ : VerySoft γ) (hf : PositiveDensity f)
    (hc : Continuous f) (hm : ∀ w, f w ≤ M)
    (hk : Expected volume (weighted E.χ E.ρ f) K) (v : Velocity) :
    Continuation.loss γ f v ≤ 1 + localCost E.κ K * M^E.α / bracket v^3 := by
  have hM := (hf.pos v).trans_le (hm v)
  have hv := bracket_pos v
  have ha : Expected volume (fun z => f (v-z)) 1 :=
    ⟨(integrable_comp_sub_left _ v).mpr hf.integrable,by rw [integral_sub_left_eq_self,hf.mass]⟩
  have hw : Expected volume (fun z => weighted E.χ E.ρ f (v-z)) K :=
    ⟨(integrable_comp_sub_left _ v).mpr hk.integrable,
      by rw [integral_sub_left_eq_self]; exact hk.le⟩
  have hr : Expected volume (localPower E.κ) (∫ z, localPower E.κ z) :=
    ⟨E.singular.localPower_integrable,le_rfl⟩
  have hi : Expected (powerLaw γ) (fun z => f (v-z))
      (1 + (8*M^E.α / bracket v^3) * (K + ∫ z, localPower E.κ z)) := by
    rw [powerLaw_expected]
    have hf' := hc.measurable
    exact (ha.add ((hw.add hr).scale (by positivity : 0 ≤ 8*M^E.α / bracket v^3))).mono
      (by fun_prop) (fun z => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hf.pos _).le)
      (E.loss_point hγ hf hm v)
  exact (spinLaw_expected γ 0 (hc.measurable.comp (measurable_const.sub measurable_id)) hi).le.trans_eq
    (by unfold localCost; ring)

end Continuation

end FengWangKac.Boltzmann
