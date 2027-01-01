import FengWangKac.BoltzmannSpatialPointExchange

/-! # Pointwise absolute collision integrals for every angular order below one -/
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

theorem raw_integrable (hf : Profile f M δ) (hγ : VerySoft γ)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hu : ν₀ < δ) (v : Velocity) :
    Integrable (Function.uncurry (Raw.exchange γ f v)) (angular b) := by
  have hm := Raw.exchange_meas hf.measurable v γ
  have hi := (hb.moment hu).const_mul (amount γ M)
  have he := Fisher.Temporal.joint (P := fun z => |Function.uncurry (Raw.exchange γ f v) z|)
    hm.abs (fun _ => abs_nonneg _) ⟨hi,le_rfl⟩
    ((angleMeasure_range hb.folded).mono fun _ hs => raw_bound hf hγ hs v)
  exact (integrable_norm_iff hm.aestronglyMeasurable).mp he.integrable

theorem physical (hf : Profile f M δ) (hγ : VerySoft γ)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hu : ν₀ < δ) (v : Velocity) :
    Raw.Absolute b γ f v ∧ Integrable (Raw.fixed γ f v) (angleMeasure b) ∧
      Boltzmann.Q (full b γ) f f v = ∫ s, Raw.fixed γ f v s ∂angleMeasure b := by
  have hi := raw_integrable hf hγ hb hu v
  have hm := Raw.effort_meas hf.measurable γ v
  have hj := (impact_integrable b 0 v hm).mp
    (hi.swap.congr (Raw.effort_map b γ f v).symm)
  have he := (integral_congr_ae (Raw.effort_map b γ f v)).symm.trans (impact_integral b 0 v hm)
  simp_rw [Raw.effort_rate] at hj he
  refine ⟨hj,hi.integral_prod_left,?_⟩
  rw [integral_prod _ hj] at he
  rw [Q_eq]
  exact he.symm.trans (integral_prod_symm _ hi.swap)

theorem collision_size (hf : Profile f M δ) (hγ : VerySoft γ)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hu : ν₀ < δ) (v : Velocity) :
    |Boltzmann.Q (full b γ) f f v| ≤ amount γ M*fractional b δ := by
  obtain ⟨_,hi,he⟩ := physical hf hγ hb hu v
  rw [he,fractional,← integral_const_mul]
  refine abs_integral_le_integral_abs.trans
    (integral_mono_ae hi.abs ((hb.moment hu).const_mul _) ?_)
  filter_upwards [angleMeasure_range hb.folded] with s hs
  exact (fixed_bound hf hγ hs v).2

theorem interpolate (hf : Profile f M δ) (hγ : VerySoft γ)
    (hu : p ∈ Ioo (0:ℝ) δ) (hr : ‖v-w‖ ∈ Ioc (0:ℝ) 2) (hs : FoldAngle s) :
    |Raw.fixed γ f v s - Raw.fixed γ f w s| ≤ 2*amount γ M*‖v-w‖^(δ-p)*s^p := by
  have hd := hu.1.trans hu.2
  have ha : p/δ ∈ Icc (0:ℝ) 1 := ⟨div_nonneg hu.1.le hd.le,(div_le_one hd).mpr hu.2.le⟩
  have h₁ := (abs_sub _ _).trans
    (add_le_add (fixed_bound hf hγ hs v).2 (fixed_bound hf hγ hs w).2)
  have h₂ := fixed_shift hf hγ hs hr
  have hn := amount_nn hf.pos γ
  have he := two_rates (Real.rpow_pos_of_pos hs.1 δ) hr.1 ha (le_refl (0:ℝ))
    (by positivity : 0 ≤ 2*amount γ M) (by linarith only [h₁] :
      |Raw.fixed γ f v s - Raw.fixed γ f w s| ≤ 0 + 2*amount γ M*s^δ) h₂
  rwa [zero_add,← Real.rpow_mul hs.1.le,mul_sub,mul_one,mul_div_cancel₀ _ hd.ne'] at he

end Spatial
end FengWangKac.Boltzmann.Continuation.Viscosity
