import FengWangKac.BoltzmannHSUavParameter
import FengWangKac.BoltzmannHSUafVelocity

/-! # Directional derivative of the regularized total variation along the actual reference path -/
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
theorem tangent_self (f h : Velocity → ℝ) (t : ℝ) : tangent f h t t = f :=
  funext fun _ => line_self _ _ _

theorem distance_secant (u : ℝ → Velocity → ℝ) (h : Velocity → ℝ) (hst : s ≠ t) :
    ‖s-t‖⁻¹ * velocityL1 (u s) (tangent (u t) h t s) =
      velocityL1 (FluxSpace.secant u t s) h := by
  rw [velocityL1,velocityL1,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have hn := sub_ne_zero.mpr hst
  have h₀ : FluxSpace.secant u t s y - h y =
      (s-t)⁻¹ * (u s y - tangent (u t) h t s y) := by
    unfold FluxSpace.secant tangent line
    field_simp
    ring
  simp only [h₀,abs_mul,abs_inv,Real.norm_eq_abs]

def variationAt (A₀ : Mixture b γ f I U₀) (g : Velocity → ℝ) (M τ : ℝ)
    (u : ℝ → Velocity → ℝ) (t : ℝ) :=
  value (A₀.mix t) g M τ (u t)

def derivativeAt (A₀ : Mixture b γ f I U₀) (g : Velocity → ℝ) (M τ : ℝ)
    (u : ℝ → Velocity → ℝ) (t : ℝ) :=
  direction (A₀.mix t) g (full b γ) M τ (u t) (flux b γ (u t))

theorem Mixture.slope_error (A₀ : Mixture b γ f I U₀) (hg : Localizer g K L)
    (hM : 0 < M) (hl : 0 < τ) (H : S.Limit φ u) (ht : 0 ≤ t) (hs : 0 ≤ s) (hst : s ≠ t)
    (hm : Measurable h) (hi : Integrable h) :
    ‖_root_.slope (variationAt A₀ g M τ u) t s -
      _root_.slope (variationAt A₀ g M τ (tangent (u t) h t)) t s‖ ≤
        velocityL1 (FluxSpace.secant u t s) h := by
  rw [slope_def_module,slope_def_module,← smul_sub,norm_smul,norm_inv,
    ← distance_secant u h hst]
  unfold variationAt
  rw [tangent_self,sub_sub_sub_cancel_right]
  have hx := H.density t ht
  have hy := H.density s hs
  exact mul_le_mul_of_nonneg_left
    (hg.value_lip (A₀.mix s) hM hl hy.measurable hy.integrable
      (tangent_meas hx.measurable hm t s) (tangent_int hx.integrable hi t s))
    (by positivity)

theorem Mixture.derivative (A₀ : Mixture b γ f I U₀) (hg : Localizer g K L)
    (hM : 0 < M) (hl : 0 < τ) (H : S.Limit φ u) (ht : 0 ≤ t) :
    HasDerivWithinAt (variationAt A₀ g M τ u) (derivativeAt A₀ g M τ u t) (Ici 0) t := by
  let q := flux b γ (u t)
  have hq : Measurable q := TimeScore.flux_meas b γ (H.density t ht).measurable
  have hi : Integrable q := flux_integrable (H.difference_integrable ht)
  have hx := H.density t ht
  let Y := variationAt A₀ g M τ (tangent (u t) q t)
  have hy : Tendsto (_root_.slope Y t) (𝓝[Ici 0 \ {t}] t)
      (𝓝 (derivativeAt A₀ g M τ u t)) :=
    hasDerivWithinAt_iff_tendsto_slope.mp
      (A₀.affine_derivative hg hM hl ht hx.measurable hx.integrable hq hi)
  have he : Tendsto (fun s => _root_.slope (variationAt A₀ g M τ u) t s -
      _root_.slope Y t s) (𝓝[Ici 0 \ {t}] t) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      ?_ (FluxSpace.secant_l1 H ht)
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact A₀.slope_error hg hM hl H ht hs.1 hs.2 hq hi
  rw [hasDerivWithinAt_iff_tendsto_slope]
  simpa only [sub_add_cancel,zero_add] using he.add hy

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
