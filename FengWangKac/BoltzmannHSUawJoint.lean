import FengWangKac.BoltzmannHSUawApply

/-! # Integrability under the joint location and de Finetti law -/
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

def responseTerm (g f h : Velocity → ℝ) (W : Rate) (M τ : ℝ) (y : Velocity) :=
  selector g f h M τ y * flow W h (zoom g y)

def referenceTerm (g f h q : Velocity → ℝ) (M τ : ℝ) (y : Velocity) :=
  q y * sensitivity M τ (f y) (spread g h y)

theorem Localizer.responseTerm_int (hg : Localizer g K L) (Λ₀ : DeFinetti Y I)
    (hb : FirstMoment b) (hγ : VerySoft γ)
    (hM : 0 < M) (hl : 0 < τ) (hf : Density f) :
    Integrable (fun z : Velocity × Sample =>
      responseTerm g f (Λ₀.f z.2) (full b γ) M τ z.1) (volume.prod Λ₀.μ) := by
  have hm : Measurable (fun z : Velocity × Sample =>
      responseTerm g f (Λ₀.f z.2) (full b γ) M τ z.1) :=
    (joint_observable Λ₀ hg.meas hf.measurable (active_cont M τ)).mul
      (joint_flow Λ₀ (full b γ) hg.meas)
  have hi (y) := (hg.probe y).response_int Λ₀ hb hγ (active_slice M τ (f y))
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨ae_of_all _ hi,?_⟩
  refine ((hf.integrable.abs.const_mul τ⁻¹).mul_const (cost b K I)).mono'
    (hm.norm.stronglyMeasurable.integral_prod_right' (ν := Λ₀.μ)).aestronglyMeasurable
    (ae_of_all _ fun y => ?_)
  have hh := (mixed_flow (hg.probe y).toProbe Λ₀ hb hγ).scale
    (show 0 ≤ τ⁻¹ * |f y| by positivity)
  rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
  refine (integral_mono (hi y).norm hh.integrable fun ξ => ?_).trans hh.le
  rw [norm_mul,Real.norm_of_nonneg (active_range _ _ _ _).1]
  exact mul_le_mul_of_nonneg_right
    (active_bound hM hl (f y) ((hg.probe y).scalar_range (Λ₀.density ξ)).1)
    (norm_nonneg _)

theorem Localizer.referenceTerm_int (hg : Localizer g K L) (Λ₀ : DeFinetti Y I)
    (M τ : ℝ) (hf : Measurable f) (hm : Measurable q₀') (hi : Integrable q₀') :
    Integrable (fun z : Velocity × Sample =>
      referenceTerm g f (Λ₀.f z.2) q₀' M τ z.1) (volume.prod Λ₀.μ) := by
  have he : Measurable (fun z : Velocity × Sample =>
      referenceTerm g f (Λ₀.f z.2) q₀' M τ z.1) :=
    (hm.comp measurable_fst).mul (joint_observable Λ₀ hg.meas hf (sensitivity_cont M τ))
  refine (hi.norm.mul_prod (integrable_const (μ := Λ₀.μ) (1:ℝ))).mono'
    he.aestronglyMeasurable (ae_of_all _ fun z => ?_)
  unfold referenceTerm
  rw [norm_mul,Real.norm_of_nonneg (sensitivity_range _ _ _ _).1]
  exact mul_le_mul_of_nonneg_left (sensitivity_range _ _ _ _).2 (norm_nonneg _)

def conditional (g f h q : Velocity → ℝ) (W : Rate) (M τ : ℝ) :=
  (∫ y, referenceTerm g f h q M τ y) - flow W h (selected g f h M τ)

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
