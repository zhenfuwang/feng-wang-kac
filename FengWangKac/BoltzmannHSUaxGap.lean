import FengWangKac.BoltzmannHSUaxAdjoint

/-! # Testing the reference flux against a bounded one-particle observable -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology InnerProductSpace ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
open Fisher Fisher.Temporal JointEntropyPair Sharp Sums Appendix LongTime
open Appendix.ClassicalUpgrade

variable {c C a A L B K M R U T t s d δ ε τ γ l D ν₀ κ η ρ θ Λ H I : ℝ}
variable {f g h ψ ϕ : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n m r k j : ℕ} {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {W : Rate} {α q x y z F G r₀ : ℝ}
variable {X : Spin} {P : Spin × Velocity → ℝ} {p : Pair} {e : Event}
variable {Z Φ : ℝ → ℝ}
variable {J : ℝ} {W' : Rate} {E : Event → ℝ}

open ParticleFI ParticleFI.Marginal KacFisherPropagation
variable {seq : ℕ → Velocity → ℝ} {ρ₀ : ℝ}
variable {U₀ : ∀ k, ℝ → Configuration k → ℝ} {r₁ : ℕ → ℝ}
variable {P₀ Q₀ : Configuration k → ℝ} {Y : ∀ k, Configuration k → ℝ}
variable {F₁ : ℕ → Configuration k → ℝ} {i j₁ : Fin k}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {Λ₀ : DeFinetti Y I} {σ : Direction}
variable {P₁ : Configuration (k+1) → ℝ} {i₁ : Fin (k+1)} {V : Configuration k}

variable {Φ₁ Φ₂ Q Z₁ : ℝ → ℝ} {p₀ : Polynomial ℝ}
variable {A₀ : Mixture b γ f I U₀}
variable {τ₀ a₀ a₁ q₀ q₁ r₂ r₃ : ℝ}
variable {a₀' a₁' q₀' q₁' : Velocity → ℝ} {V₁ : ℝ → Velocity → ℝ}
variable {χ : ℝ → ℝ → ℝ}
variable {A₁ : Velocity → ℝ}

open Fluctuation

theorem raw_gap (ha : UnitTest ψ) (hi : Integrable E W.law)
    (hi' : Integrable E W'.law) :
    ‖(∫ e, W e * (ψ (before e).1 * E e) ∂events) -
      ∫ e, W' e * (ψ (before e).1 * E e) ∂events‖ ≤
      ∫ e, ‖W e * E e - W' e * E e‖ ∂events := by
  have h₁ : Integrable (fun e => W e * (ψ (before e).1 * E e)) events :=
    W.pair.law_integrable.mp (ha.test_int (W := W) hi)
  have h₂ : Integrable (fun e => W' e * (ψ (before e).1 * E e)) events :=
    W'.pair.law_integrable.mp (ha.test_int (W := W') hi')
  have h₃ : Integrable (fun e => W e * E e) events := W.pair.law_integrable.mp hi
  have h₄ : Integrable (fun e => W' e * E e) events := W'.pair.law_integrable.mp hi'
  rw [← integral_sub h₁ h₂]
  refine norm_integral_le_of_norm_le (h₃.sub' h₄).norm (ae_of_all _ fun e => ?_)
  rw [mul_left_comm,mul_left_comm (W' e),← mul_sub,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (ha.abs_le _)

theorem flow_gap (ha : UnitTest ψ) (hw : W.pair.Bounded R) (hh : Density h)
    (hle : ∀ e, W e ≤ full b γ e) (hi : Integrable (difference h) (full b γ).law) :
    ‖(∫ v, ψ v * flux b γ h v) - flow W h ψ‖ ≤ discrepancy (full b γ) W h := by
  have hi' := cutoff_transfer hi (difference_meas hh.measurable) hle
  rw [flow_weighted ha hw hh,flux_eq,collision_test hi ha.meas ha.abs_le]
  exact raw_gap ha hi hi'

def gateError (M : ℝ) (f q : Velocity → ℝ) :=
  ∫ y, |q y| * (1-gate M (f y))

theorem gate_error_int (M : ℝ) (hf : Measurable f) (hi : Integrable h) :
    Integrable (fun y => |h y| * (1-gate M (f y))) := by
  have ha : UnitTest (fun y => 1 - gate M (f y)) :=
    ⟨measurable_const.sub ((gate_cont M).measurable.comp hf),fun y =>
      ⟨sub_nonneg.mpr (gate_range _ _).2,sub_le_self _ (gate_range _ _).1⟩⟩
  exact (ha.integrable hi.abs).congr (ae_of_all _ fun _ => mul_comm _ _)

theorem referenceTerm_int (hg : Smoothing g K 1) (hf : Measurable f) (hh : Measurable h)
    (hi : Integrable q₀') (M τ : ℝ) :
    Integrable (referenceTerm g f h q₀' M τ) := by
  have ha : UnitTest (fun y => sensitivity M τ (f y) (spread g h y)) :=
    ⟨(sensitivity_cont M τ).measurable.comp
      (hf.prodMk (hg.spread_meas hh)),fun y => sensitivity_range _ _ _ _⟩
  exact (ha.integrable hi).congr (ae_of_all _ fun _ => mul_comm _ _)

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
