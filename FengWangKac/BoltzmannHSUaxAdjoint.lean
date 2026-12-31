import FengWangKac.BoltzmannHSUawExchange
import FengWangKac.BoltzmannHSLrTesting

/-! # Testing a bounded collision density by the tagged-particle observable -/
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

theorem UnitTest.abs_le (ha : UnitTest ψ) (v : Velocity) : ‖ψ v‖ ≤ 1 :=
  (Real.norm_of_nonneg (ha.range v).1).le.trans (ha.range v).2

theorem UnitTest.test_int (ha : UnitTest ψ) (hi : Integrable E W.law) :
    Integrable (fun e => ψ (before e).1 * E e) W.law :=
  hi.bdd_mul (ha.meas.comp before_meas.fst).aestronglyMeasurable
    ⟨1,fun _ => ha.abs_le _⟩

theorem UnitTest.pair_int (ha : UnitTest ψ) (hw : W.pair.Bounded R) (hh : Density h) :
    Integrable (fun e => ψ (after e).1 * product h h (before e)) W.law := by
  have hp : Integrable (product h h) := hh.integrable.mul_prod hh.integrable
  exact (hw.source hp).bdd_mul (ha.meas.comp after_meas.fst).aestronglyMeasurable
    ⟨1,fun _ => ha.abs_le _⟩

theorem reversal_sub {D E : Event → ℝ} (hi : Integrable E W.law) (hk : Integrable D W.law) :
    (∫ e, E e - D e ∂W.law) = ∫ e, E (reversal e) - D e ∂W.law := by
  have hj : Integrable (fun e => E (reversal e)) W.law :=
    W.reverse_preserving.integrable_comp_of_integrable hi
  have he : (∫ e, E (reversal e) ∂W.law) = ∫ e, E e ∂W.law :=
    W.reverse_preserving.integral_comp' E
  rw [integral_sub hi hk,integral_sub hj hk,he]

theorem flow_test (ha : UnitTest ψ) (hw : W.pair.Bounded R) (hh : Density h) :
    flow W h ψ = ∫ e, ψ (before e).1 * difference h e ∂W.law := by
  let E := fun e => ψ (after e).1 * product h h (before e)
  let D := fun e => ψ (before e).1 * product h h (before e)
  have hi : Integrable E W.law := ha.pair_int hw hh
  have hp : Integrable (product h h) := hh.integrable.mul_prod hh.integrable
  have hc : Integrable (fun e => product h h (before e)) W.law := hw.source hp
  have hk : Integrable D W.law := ha.test_int hc
  have hx : flow W h ψ = ∫ e, E e - D e ∂W.law := by
    simp only [flow,impact,E,D,sub_mul]
  have hy : (∫ e, ψ (before e).1 * difference h e ∂W.law) =
      ∫ e, E (reversal e) - D e ∂W.law := by
    simp only [E,D,before_reverse,after_reverse,difference,mul_sub]
  exact hx.trans ((reversal_sub hi hk).trans hy.symm)

theorem flow_weighted (ha : UnitTest ψ) (hw : W.pair.Bounded R) (hh : Density h) :
    flow W h ψ = ∫ e, W e * (ψ (before e).1 * difference h e) ∂events :=
  (flow_test ha hw hh).trans
    (W.pair.law_integral (fun e => ψ (before e).1 * difference h e))

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
