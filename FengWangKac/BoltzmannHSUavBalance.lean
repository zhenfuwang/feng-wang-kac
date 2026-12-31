import FengWangKac.BoltzmannHSUavPath

/-! # Exact integrated balance of the regularized comparison -/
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
theorem Localizer.direction_int (hg : Localizer g K L) (Λ₀ : DeFinetti Y I)
    (hb : FirstMoment b) (hγ : VerySoft γ)
    (hM : 0 < M) (hl : 0 < τ) (hf : Measurable f) (hi : Integrable f)
    (hh : Measurable h) (hj : Integrable h) :
    Integrable (fun y => drift Λ₀ (zoom g y) (full b γ) M τ (f y) (h y)) := by
  have hm := (hh.mul (average_meas Λ₀ hg.meas hf (sensitivity_cont M τ))).sub
    (response_meas Λ₀ (full b γ) hg.meas hf (active_cont M τ))
  exact (direction_bound_integrable hi hj τ K I b).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun y => (hg.probe y).drift_bound Λ₀ hb hγ hM hl _ _)

theorem Mixture.derivative_bound (A₀ : Mixture b γ f I U₀) (hg : Localizer g K L)
    (hM : 0 < M) (hl : 0 < τ) (H : S.Limit φ u) (ht : 0 ≤ t) :
    ‖derivativeAt A₀ g M τ u t‖ ≤ fluxPrice b γ f + τ⁻¹ * cost b K I := by
  have hx := H.density t ht
  have hi := flux_integrable (H.difference_integrable ht)
  refine (norm_integral_le_of_norm_le (direction_bound_integrable hx.integrable hi τ K I b)
    (ae_of_all _ fun y => (hg.probe y).drift_bound (A₀.mix t) A₀.moment A₀.soft hM hl
      (u t y) (flux b γ (u t) y))).trans ?_
  rw [integral_add hi.abs ((hx.integrable.abs.const_mul _).mul_const _),
    integral_mul_const,integral_const_mul]
  simp only [abs_of_nonneg (hx.nonneg _),hx.mass,mul_one,← Real.norm_eq_abs]
  exact add_le_add_right (H.flux_l1 ht) _

theorem Mixture.value_continuous (A₀ : Mixture b γ f I U₀) (hg : Localizer g K L)
    (hM : 0 < M) (hl : 0 < τ) (H : S.Limit φ u) :
    ContinuousOn (variationAt A₀ g M τ u) (Ici 0) :=
  fun _ ht => (A₀.derivative hg hM hl H ht).continuousWithinAt

theorem Mixture.balance (A₀ : Mixture b γ f I U₀) (hg : Localizer g K L)
    (hM : 0 < M) (hl : 0 < τ) (H : S.Limit φ u) (ht : 0 ≤ t) :
    IntegrableOn (derivativeAt A₀ g M τ u) (Ioc 0 t) ∧
    variationAt A₀ g M τ u t - variationAt A₀ g M τ u 0 =
      ∫ r in Ioc 0 t, derivativeAt A₀ g M τ u r := by
  have ha (r : ℝ) (hr : 0 < r) := (A₀.derivative hg hM hl H hr.le).hasDerivAt
    (Ici_mem_nhds hr)
  have hm : AEStronglyMeasurable (derivativeAt A₀ g M τ u) (volume.restrict (Ioc 0 t)) := by
    refine (measurable_deriv (variationAt A₀ g M τ u)).aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact (ha _ hr.1).deriv
  have hi : IntegrableOn (derivativeAt A₀ g M τ u) (Ioc 0 t) := by
    refine (integrableOn_const (C := fluxPrice b γ f + τ⁻¹ * cost b K I)
      measure_Ioc_lt_top.ne).mono' hm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact A₀.derivative_bound hg hM hl H hr.1.le
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
    ((A₀.value_continuous hg hM hl H).mono Icc_subset_Ici_self)
    (fun r hr => ha r hr.1) ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr hi)
  rw [intervalIntegral.integral_of_le ht] at he
  exact ⟨hi,he.symm⟩

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
