import FengWangKac.BoltzmannHSUasMoment
import Mathlib.Topology.ContinuousMap.Weierstrass

/-! # Bounded observables of conditional density averages -/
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
theorem scalar_measurable (Λ₀ : DeFinetti Y I) (hm : Measurable ψ) :
    Measurable (fun ξ => scalar ψ (Λ₀.f ξ)) :=
  (((hm.comp measurable_snd).mul Λ₀.joint).stronglyMeasurable.integral_prod_right'
    (ν := volume)).measurable

theorem flow_measurable (Λ₀ : DeFinetti Y I) (W : Rate) (hm : Measurable ψ) :
    Measurable (fun ξ => flow W (Λ₀.f ξ) ψ) := by
  letI : SFinite events := Measure.prod.instSFinite (μ := (volume : Measure Pair)) (ν := surface)
  have hp : Measurable (fun z : Sample × Event => product (Λ₀.f z.1) (Λ₀.f z.1) (before z.2)) :=
    (Λ₀.joint.comp (measurable_fst.prodMk (before_meas.fst.comp measurable_snd))).mul
      (Λ₀.joint.comp (measurable_fst.prodMk (before_meas.snd.comp measurable_snd)))
  simp only [flow_raw]
  exact (((W.measurable.comp measurable_snd).mul
    (((impact_meas hm).comp measurable_snd).mul hp)).stronglyMeasurable.integral_prod_right'
      (ν := events)).measurable

theorem SmoothProbe.average_int (hp : SmoothProbe ψ K M) (Λ₀ : DeFinetti Y I)
    (hΦ : Continuous Φ) : Integrable (fun ξ => Φ (scalar ψ (Λ₀.f ξ))) Λ₀.μ := by
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0:ℝ) M) hΦ.continuousOn
  exact (integrable_const D).mono'
    (hΦ.measurable.comp (scalar_measurable Λ₀ hp.meas)).aestronglyMeasurable
    (ae_of_all _ fun ξ => hD _ (hp.scalar_range (Λ₀.density ξ)))

theorem SmoothProbe.average_diff (hp : SmoothProbe ψ K M) (Λ₀ : DeFinetti Y I)
    (h₁ : Continuous Φ₁) (h₂ : Continuous Φ₂) (hε : ∀ x ∈ Icc 0 M, ‖Φ₁ x - Φ₂ x‖ ≤ ε) :
    ‖average Λ₀ ψ Φ₁ - average Λ₀ ψ Φ₂‖ ≤ ε := by
  rw [average,average,← integral_sub (hp.average_int Λ₀ h₁) (hp.average_int Λ₀ h₂)]
  exact (norm_integral_le_of_norm_le (integrable_const ε) (ae_of_all _ fun ξ =>
    hε _ (hp.scalar_range (Λ₀.density ξ)))).trans_eq (by simp)

theorem SmoothProbe.average_add (hp : SmoothProbe ψ K M) (Λ₀ : DeFinetti Y I)
    (h₁ : Continuous Φ₁) (h₂ : Continuous Φ₂) :
    average Λ₀ ψ (fun x => Φ₁ x + Φ₂ x) = average Λ₀ ψ Φ₁ + average Λ₀ ψ Φ₂ :=
  integral_add (hp.average_int Λ₀ h₁) (hp.average_int Λ₀ h₂)

theorem average_scale (Λ₀ : DeFinetti Y I) (ψ : Velocity → ℝ) (Φ : ℝ → ℝ) (C : ℝ) :
    average Λ₀ ψ (fun x => C * Φ x) = C * average Λ₀ ψ Φ :=
  integral_const_mul _ _

theorem average_const (Λ₀ : DeFinetti Y I) (ψ : Velocity → ℝ) (C : ℝ) :
    average Λ₀ ψ (fun _ => C) = C := by simp [average]

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
