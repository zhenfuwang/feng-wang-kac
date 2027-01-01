import FengWangKac.BoltzmannSpatialPointBudget

/-! # Absolute convergence and spatial increments at fixed scattering angle -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace Spatial
open LocalMass LocalMass.Interior LocalMass.Interior.Bootstrap
open LocalMass.Interior.Bootstrap.Flow
open Appendix.ClassicalUpgrade hiding sample
open EndpointStrip
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {X Y : ℝ}
variable {j k : ℕ} {H N Z G E P Q p q θ ξ α₀ β₀ δ₀ : ℝ}
variable {h y z x₁ v₁ w₁ : Velocity} {J J' : Spin} {ψ χ : Velocity → ℝ}
variable {F : Spin × Velocity → ℝ} {U : Velocity → ℝ} {A₀ : Spin → ℝ}
variable {e e' σ : Direction} {L₀ V W : Frame} {H₀ : Velocity → ℝ}
open Comparison

open Decay
variable {v₂ w₂ : Velocity} {P₁ P₂ P₃ P₄ : Spin → Velocity}

theorem raw_bound (hf : Profile f M δ) (hγ : VerySoft γ) (hs : FoldAngle s)
    (v : Velocity) :
    Expected (spinLaw 0) (fun J => |Raw.exchange γ f v s J|) (amount γ M*s^δ) := by
  refine (angular_toll hf hs hγ v).mono_ae
    ((Raw.exchange_meas hf.measurable v γ).comp measurable_prodMk_left).abs
    (ae_of_all _ fun _ => abs_nonneg _) ?_
  filter_upwards [spinLaw_pos 0] with J hJ
  have he := (angle_kick hs J).trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left zero_le_one) hs.1.le)
  apply product_toll hf hs.1 hγ hJ (v₁ := Raw.jolt v s J) (v := v)
    (w := partner v J) (w₁ := Raw.mate v s J)
  · rwa [Raw.jolt,add_sub_cancel_left]
  rwa [Raw.mate,sub_right_comm,sub_self,zero_sub,norm_neg]

theorem fixed_bound (hf : Profile f M δ) (hγ : VerySoft γ) (hs : FoldAngle s)
    (v : Velocity) :
    Integrable (Raw.exchange γ f v s) (spinLaw 0) ∧
      |Raw.fixed γ f v s| ≤ amount γ M*s^δ := by
  have hm : Measurable (Raw.exchange γ f v s) :=
    (Raw.exchange_meas hf.measurable v γ).comp measurable_prodMk_left
  have he := raw_bound hf hγ hs v
  exact ⟨(integrable_norm_iff hm.aestronglyMeasurable).mp he.integrable,
    abs_integral_le_integral_abs.trans he.le⟩

theorem raw_shift (hf : Profile f M δ) (hγ : VerySoft γ) (hs : FoldAngle s)
    (hr : r ∈ Ioc (0:ℝ) 2) (hh : ‖h‖ ≤ r) (v : Velocity) :
    Expected (spinLaw 0) (fun J => |Raw.exchange γ f (v+h) s J - Raw.exchange γ f v s J|)
      (2*amount γ M*r^δ) := by
  have ha := translation_toll hf hr hh hγ (incoming_marginal v)
    (continuous_partner continuous_const continuous_id).measurable
  have hb := translation_toll hf hr hh hγ (outgoing_marginal v hs)
    ((continuous_partner continuous_const continuous_id).sub
      (continuous_kick continuous_const continuous_id)).measurable
  have hm (x : Velocity) : Measurable (Raw.exchange γ f x s) :=
    (Raw.exchange_meas hf.measurable x γ).comp measurable_prodMk_left
  refine ((hb.add ha).mono_ae ((hm (v+h)).sub (hm v)).abs
    (ae_of_all _ fun _ => abs_nonneg _) ?_).trans (le_of_eq (by ring))
  filter_upwards [spinLaw_pos 0] with J hJ
  have he (y : Velocity) : ‖y+h-y‖ ≤ r*(1+|J.1|) := by
    rw [add_sub_cancel_left]
    exact hh.trans (le_mul_of_one_le_right hr.1.le (le_add_of_nonneg_right (abs_nonneg _)))
  have hi := product_toll hf hr.1 hγ hJ (he v) (he (partner v J))
  have hj := product_toll hf hr.1 hγ hJ (he (Raw.jolt v s J)) (he (Raw.mate v s J))
  have h₁ : partner (v+h) J = partner v J+h := by unfold partner; abel
  have h₂ : v+h+Boltzmann.kick s J = Raw.jolt v s J+h := by unfold Raw.jolt; abel
  have h₃ : partner v J+h-Boltzmann.kick s J = Raw.mate v s J+h := by unfold Raw.mate; abel
  rw [Raw.exchange,Raw.exchange,← mul_sub,spinChange,spinChange,h₁,h₂,h₃,
    sub_sub_sub_comm,mul_sub]
  exact (abs_sub _ _).trans (add_le_add hj hi)

theorem fixed_shift (hf : Profile f M δ) (hγ : VerySoft γ) (hs : FoldAngle s)
    (hr : ‖v-w‖ ∈ Ioc (0:ℝ) 2) :
    |Raw.fixed γ f v s - Raw.fixed γ f w s| ≤ 2*amount γ M*‖v-w‖^δ := by
  have he := raw_shift hf hγ hs hr (le_refl ‖v-w‖) w
  rw [Raw.fixed,Raw.fixed,← integral_sub (fixed_bound hf hγ hs v).1 (fixed_bound hf hγ hs w).1]
  simp only [add_sub_cancel] at he
  exact abs_integral_le_integral_abs.trans he.le

end Spatial
end FengWangKac.Boltzmann.Continuation.Viscosity
