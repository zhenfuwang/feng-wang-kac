import FengWangKac.BoltzmannHSLsAngles

/-! # A quantitative estimate for angular power laws -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Viscosity
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory LongTime Appendix
open Sharp.Sobolev

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ} {e e' : Direction} {b₁ b₂ b' : Angular}
variable {ν₁ ν₂ D₁ D₂ l₁ l₂ : ℝ} {β₁ β₂ : ℝ → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ}
variable {q : ℝ → Velocity → ℝ} {γ' : ℝ}
variable {G J H : Velocity → Velocity} {Gs : ℕ → Velocity → Velocity}
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable {μ : Measure Ω} {μ' : Measure Ω'}
variable {V W : Ω → Velocity} {Vs Ws : ℕ → Ω → Velocity}
variable {𝒰 : Ultrafilter ℕ}

variable {φ : ℕ → ℕ} {ψ : Velocity → ℝ}


open Appendix.Regularized

variable {W₀ : Rate} {F F' : Event → ℝ} {X₀ : Spin}
variable {V₀ : Event} {M₀ : ℝ≥0∞}


namespace Modulus
open Appendix.ClassicalUpgrade (modulus firstMoment)

theorem power (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1) (hr : 0 < r) :
    modulus b r ≤ angularConstant D ν₀ * r^(1-ν₀) := by
  have ha : (angleMeasure b).restrict (Ioc 0 (π/2)) = angleMeasure b :=
    Measure.restrict_eq_self_of_ae_mem (angleMeasure_range hb.folded)
  have hh := (firstMoment hb hν).integrable hr.le
  have hm := hb.measurable.ennreal_ofReal
  have hf : ∀ᵐ s ∂volume.restrict (Ioc 0 (π/2)), ENNReal.ofReal (β s) < ⊤ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hi : IntegrableOn (fun s => (ENNReal.ofReal (β s)).toReal • min s r) (Ioc 0 (π/2)) :=
    (integrable_withDensity_iff_integrable_smul' hm hf).mp (by rw [← hb.marginal,ha];exact hh)
  obtain ⟨hj,he⟩ := major_integral hr (show ν₀ ∈ Ioo (0:ℝ) 1 from ⟨hb.exponent.1,hν⟩)
  rw [modulus,← ha,hb.marginal,integral_withDensity_eq_integral_toReal_smul hm hf]
  refine (integral_mono_ae hi ((hj.const_mul D).integrableOn) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hp := hs.1
    have hn : 0 ≤ β s :=
      (mul_pos hb.lower_pos (Real.rpow_pos_of_pos hp _)).le.trans (hb.lower s hs)
    rw [ENNReal.toReal_ofReal hn,smul_eq_mul,← major_eq hp,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hb.upper s hs) (le_min hp.le hr.le)
  refine (setIntegral_le_integral (hj.const_mul D)
    (ae_of_all _ fun s => mul_nonneg hb.upper_pos.le (major_nonneg hr s _))).trans_eq ?_
  rw [integral_const_mul,he,angularConstant]
  ring

end Modulus

end Continuation.Viscosity
end FengWangKac.Boltzmann
