import FengWangKac.BoltzmannRadialTraceJump

/-! # Averaging angular increments without a loss of arc length -/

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

def shellAction (f : Velocity → ℝ) (S : Shell) :=
  ∫⁻ e, ENNReal.ofReal (actionDensity f (atDirection S e)) ∂surface

theorem dir_cont (S : Shell) : Continuous (atDirection S) := by
  unfold atDirection assemble
  fun_prop

theorem expected_path (hf : LogSlice f c C a A L) (S : Shell) (t : ℝ) :
    surface univ * (∫⁻ U, ∫⁻ r in Ioc (0:ℝ) t,
      ENNReal.ofReal (actionDensity f (path S U r)) ∂volume ∂uniformFrame) =
      ENNReal.ofReal t * shellAction f S := by
  have hm : Measurable (fun z : Frame × ℝ =>
      ENNReal.ofReal (actionDensity f (path S z.1 z.2))) :=
    ((action_continuous hf).comp (path_cont S)).measurable.ennreal_ofReal
  have hh (r : ℝ) : surface univ * (∫⁻ U, ENNReal.ofReal (actionDensity f
      (path S U r)) ∂uniformFrame) = shellAction f S :=
    (surface_frame ((action_continuous hf).comp
      (dir_cont S)).measurable.ennreal_ofReal (meridian r)).symm
  rw [lintegral_lintegral_swap (f := fun U r =>
    ENNReal.ofReal (actionDensity f (path S U r))) hm.aemeasurable,
    ← lintegral_const_mul' _ _ (measure_ne_top _ _)]
  simp_rw [hh]
  rw [setLIntegral_const,Real.volume_Ioc,sub_zero,mul_comm]

theorem jump_mean (hf : LogSlice f c C a A L) (S : Shell) (ht : 0 < t) :
    surface univ * (∫⁻ U, ENNReal.ofReal (shellJump f S (scatterPair t U)) ∂uniformFrame) ≤
      ENNReal.ofReal (4*t^2*(S.2:ℝ)) * shellAction f S := by
  have hp : 0 < (S.2:ℝ) := S.2.property
  have he : ENNReal.ofReal (4*t^2*(S.2:ℝ)) =
      ENNReal.ofReal (4*(t*(S.2:ℝ))) * ENNReal.ofReal t := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  rw [he,mul_assoc,← expected_path hf S t,mul_left_comm _ (surface univ),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine mul_le_mul_left' (lintegral_mono fun U => ?_) _
  have hc : Continuous (fun r => actionDensity f (path S U r)) :=
    path_action hf S U
  refine (ENNReal.ofReal_le_ofReal (shell_jump hf S U ht)).trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity),ofReal_integral_eq_lintegral_ofReal
    (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self) (ae_of_all _ fun _ =>
      action_nonneg hf.density _)]

end RadialTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
