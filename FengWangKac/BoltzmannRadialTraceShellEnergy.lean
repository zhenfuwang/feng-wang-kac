import FengWangKac.BoltzmannRadialTraceEnergy

/-! # An integrable bound for the square increments across all shells -/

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

open TimeScore

def kineticBill (f : Velocity → ℝ) (S : Shell) :=
  ENNReal.ofReal ((S.2:ℝ)^(-3:ℝ)) * shellAction f S

theorem kineticBill_bound (hf : LogSlice f c C a A L) (hi : information f ≤ H) :
    (∫⁻ S, kineticBill f S ∂shells) ≤ ENNReal.ofReal (H^2) := by
  let J := fun p => speed p ^ (-3:ℝ) * actionDensity f p
  have hm : Measurable J := (continuous_speed.measurable.pow_const _).mul (action_measure hf)
  have hd : ∀ p, 0 ≤ J p := fun p =>
    mul_nonneg (Real.rpow_nonneg (speed_nonneg _) _) (action_nonneg hf.density _)
  have hh := cube_bound hf hi
  have he := ENNReal.ofReal_le_ofReal hh.le
  rw [ofReal_integral_eq_lintegral_ofReal hh.integrable (ae_of_all _ hd),
    ← shell_preserving.lintegral_comp hm.ennreal_ofReal,
    lintegral_prod _ (show Measurable (fun z : Shell × Direction =>
      ENNReal.ofReal (J (Function.uncurry atDirection z))) from
        hm.ennreal_ofReal.comp shell_preserving.measurable).aemeasurable] at he
  refine le_trans (le_of_eq (lintegral_congr (fun S => ?_))) he
  unfold kineticBill shellAction
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr (fun e => ?_)
  change _ = ENNReal.ofReal (J (atDirection S e))
  unfold J
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg (speed_nonneg _) _),speed_atDirection]

theorem kineticBill_meas (hf : LogSlice f c C a A L) : Measurable (kineticBill f) := by
  have hm : Measurable (fun z : Shell × Direction =>
      ENNReal.ofReal (actionDensity f (atDirection z.1 z.2))) :=
    ((action_measure hf).comp shell_preserving.measurable).ennreal_ofReal
  exact ((measurable_subtype_coe.comp measurable_snd).pow_const _).ennreal_ofReal.mul
    (hm.lintegral_prod_right' (ν := surface))

end RadialTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
