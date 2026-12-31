import FengWangKac.BoltzmannHSUawSelection
import FengWangKac.BoltzmannHSUahIntegral

/-! # Passing an integrable selector through the non-cutoff collision functional -/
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

theorem translated_motion (hm : Measurable g) (hh : Measurable h) :
    Measurable (fun z : Velocity × Event => motion h (zoom g z.1) z.2) := by
  have hx : Measurable (fun z : Velocity × Event => impact (zoom g z.1) z.2) :=
    (hm.comp (measurable_fst.sub (after_meas.fst.comp measurable_snd))).sub
      (hm.comp (measurable_fst.sub (before_meas.fst.comp measurable_snd)))
  exact hx.mul ((hh.comp (before_meas.fst.comp measurable_snd)).mul
    (hh.comp (before_meas.snd.comp measurable_snd)))

theorem Localizer.motion_int (hg : Localizer g K L) (ha : UnitTest ϕ) (hi : Integrable ϕ)
    (hh : Density h) (hb : FirstMoment b) (hγ : VerySoft γ)
    (he : InverseBound h H) (hH : 0 ≤ H) :
    Integrable (fun z : Velocity × Event => ϕ z.1 * motion h (zoom g z.1) z.2)
      (volume.prod (full b γ).law) := by
  haveI : SFinite (full b γ).law := TimeScore.rate_sfinite _
  have ht := (displacement_bound hh hγ he hH hb).integrable.const_mul K
  refine (hi.norm.mul_prod ht).mono'
    ((ha.meas.comp measurable_fst).mul
      (translated_motion hg.meas hh.measurable)).aestronglyMeasurable
    (ae_of_all _ fun z => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left ((hg.probe z.1).dominated hh z.2) (norm_nonneg _)

theorem Smoothing.motion_eq (hg : Smoothing g K 1) (ha : UnitTest ϕ) (h : Velocity → ℝ)
    (e : Event) :
    (∫ y, ϕ y * motion h (zoom g y) e) = motion h (pull g ϕ) e := by
  unfold motion impact zoom
  rw [hg.pull_difference ha]
  simp only [← integral_mul_const,mul_assoc]

theorem Localizer.flow_pull (hg : Localizer g K L) (hs : Smoothing g L 1)
    (ha : UnitTest ϕ) (hi : Integrable ϕ)
    (hh : Density h) (hb : FirstMoment b) (hγ : VerySoft γ)
    (he : InverseBound h H) (hH : 0 ≤ H) :
    (∫ y, ϕ y * flow (full b γ) h (zoom g y)) = flow (full b γ) h (pull g ϕ) := by
  haveI : SFinite (full b γ).law := TimeScore.rate_sfinite _
  have hj := hg.motion_int ha hi hh hb hγ he hH
  have hswap := (integral_prod _ hj).symm.trans (integral_prod_symm _ hj)
  simp only [hs.motion_eq ha,integral_const_mul] at hswap
  exact hswap

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
