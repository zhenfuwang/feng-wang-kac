import FengWangKac.BoltzmannHSUavValue

/-! # Integrating pointwise derivatives with a common difference-quotient majorant -/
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
theorem integral_derivative (ht : 0 ≤ t)
    (hi : ∀ s ≥ 0, Integrable (V₁ s)) (hd : ∀ y, HasDerivWithinAt (fun s => V₁ s y)
      (g y) (Ici 0) t) (hh : Integrable h)
    (hm : ∀ s ≥ 0, ∀ y, ‖V₁ s y - V₁ t y‖ ≤ h y * ‖s-t‖) :
    HasDerivWithinAt (fun s => ∫ y, V₁ s y) (∫ y, g y) (Ici 0) t := by
  let F := fun s y => (s-t)⁻¹ * (V₁ s y - V₁ t y)
  have hv : Tendsto (fun s => ∫ y, F s y) (𝓝[Ici 0 \ {t}] t) (𝓝 (∫ y, g y)) := by
    refine tendsto_integral_filter_of_dominated_convergence h ?_ ?_ hh
      (ae_of_all _ fun y => ?_)
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact (((hi s hs.1).sub' (hi t ht)).const_mul _).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with s hs
      refine ae_of_all _ fun y => ?_
      have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (show s ≠ t from hs.2))
      unfold F
      rw [norm_mul,norm_inv]
      exact (mul_le_mul_of_nonneg_left (hm s hs.1 y) (by positivity : 0 ≤ ‖s-t‖⁻¹)).trans_eq
        (by field_simp)
    simpa only [slope_def_module,smul_eq_mul,F] using
      (hasDerivWithinAt_iff_tendsto_slope.mp (hd y))
  rw [hasDerivWithinAt_iff_tendsto_slope]
  refine hv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  simp only [slope_def_module,smul_eq_mul,F,integral_const_mul,integral_sub (hi s hs.1) (hi t ht)]

theorem direction_bound_integrable (hi : Integrable f) (hj : Integrable h)
    (τ K I : ℝ) (b : Angular) :
    Integrable (fun y => |h y| + τ⁻¹ * |f y| * cost b K I) :=
  hj.abs.add'' ((hi.abs.const_mul _).mul_const _)

def tangent (f h : Velocity → ℝ) (t s : ℝ) (y : Velocity) :=
  line (f y) (h y) t s

theorem tangent_meas (hf : Measurable f) (hh : Measurable h) (t s : ℝ) :
    Measurable (tangent f h t s) := hf.add (measurable_const.mul hh)

theorem tangent_int (hf : Integrable f) (hh : Integrable h) (t s : ℝ) :
    Integrable (tangent f h t s) := hf.add'' (hh.const_mul (s-t))

theorem Mixture.affine_derivative (A₀ : Mixture b γ f I U₀) (hg : Localizer g K L)
    (hM : 0 < M) (hl : 0 < τ) (ht : 0 ≤ t)
    (hf : Measurable a₀') (hi : Integrable a₀') (hh : Measurable q₀') (hj : Integrable q₀') :
    HasDerivWithinAt (fun s => value (A₀.mix s) g M τ (tangent a₀' q₀' t s))
      (direction (A₀.mix t) g (full b γ) M τ a₀' q₀') (Ici 0) t := by
  refine integral_derivative ht
    (fun s _ => hg.value_int _ hM hl (tangent_meas hf hh t s) (tangent_int hi hj t s))
    (fun y => A₀.line_derivative (hg.probe y) hM hl ht (a₀' y) (q₀' y))
    (direction_bound_integrable hi hj τ K I b) (fun s hs y => ?_)
  simp only [tangent,line_self]
  exact A₀.line_modulus (hg.probe y) hM hl hs ht _ _

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
