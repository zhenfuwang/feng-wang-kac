import FengWangKac.BoltzmannHSUaxGap

/-! # Price of testing the reference equation by a pulled selector -/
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

theorem point_gate (x y q M τ : ℝ) :
    ‖q * sensitivity M τ x y - active M τ x y * q‖ ≤ |q| * (1 - gate M x) := by
  rw [show q * sensitivity M τ x y - active M τ x y * q =
    -(q * (1-gate M x)) * active M τ x y by unfold sensitivity; ring,
    norm_mul,norm_neg,norm_mul,Real.norm_eq_abs q,
    Real.norm_of_nonneg (sub_nonneg.mpr (gate_range M x).2),
    Real.norm_of_nonneg (active_range _ _ _ _).1]
  exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (sub_nonneg.mpr
    (gate_range _ _).2)) (active_range _ _ _ _).2

theorem Smoothing.gate_error (hg : Smoothing g K 1) (hf : Measurable f) (hh : Measurable h)
    (hi : Integrable q₀') (M τ : ℝ) :
    ‖(∫ y, referenceTerm g f h q₀' M τ y) - ∫ y, selector g f h M τ y * q₀' y‖ ≤
      gateError M f q₀' := by
  rw [← integral_sub (referenceTerm_int hg hf hh hi M τ)
    ((hg.selector_unit hf hh M τ).integrable hi)]
  exact norm_integral_le_of_norm_le (gate_error_int M hf hi)
    (ae_of_all _ fun _ => point_gate _ _ _ _ _)

theorem Smoothing.pull_error (hg : Smoothing g K 1) (ha : UnitTest ϕ)
    (hm : Measurable f) (hi : Integrable f) :
    ‖(∫ v, ϕ v * f v) - ∫ v, pull g ϕ v * f v‖ ≤ velocityL1 (spread g f) f := by
  have hh := hg.spread_int hm hi
  rw [norm_sub_rev,hg.transfer ha hm hi,← integral_sub (ha.integrable hh) (ha.integrable hi)]
  refine norm_integral_le_of_norm_le (hh.sub' hi).abs (ae_of_all _ fun v => ?_)
  rw [← mul_sub,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (ha.abs_le v)).trans_eq (Real.norm_eq_abs _)

theorem reference_error (hg : Smoothing g K 1) (hf : Density f) (hh : Density h)
    (hm : Measurable q₀') (hi : Integrable q₀') (M τ : ℝ) :
    ‖(∫ y, referenceTerm g f h q₀' M τ y) - ∫ y, selected g f h M τ y * q₀' y‖ ≤
      gateError M f q₀' + velocityL1 (spread g q₀') q₀' :=
  (norm_sub_le_norm_sub_add_norm_sub _ (∫ y, selector g f h M τ y * q₀' y) _).trans
    (add_le_add (hg.gate_error hf.measurable hh.measurable hi M τ)
      (hg.pull_error (hg.selector_unit hf.measurable hh.measurable M τ) hm hi))

theorem reference_flow (hg : Smoothing g K 1) (hf : Density f) (hh : Density h)
    (hw : W.pair.Bounded R) (hle : ∀ e, W e ≤ full b γ e)
    (hi : Integrable (difference f) (full b γ).law) (M τ : ℝ) :
    (∫ y, referenceTerm g f h (flux b γ f) M τ y) - flow W f (selected g f h M τ) ≤
      gateError M f (flux b γ f) + velocityL1 (spread g (flux b γ f)) (flux b γ f) +
        discrepancy (full b γ) W f := by
  have ha := hg.selected_unit hf.measurable hh.measurable M τ
  have h₁ := reference_error hg hf hh (TimeScore.flux_meas b γ hf.measurable)
    (flux_integrable hi) M τ
  have h₂ := flow_gap ha hw hf hle hi
  exact (le_abs_self _).trans ((Real.norm_eq_abs _).ge.trans
    ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h₁ h₂)))

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
