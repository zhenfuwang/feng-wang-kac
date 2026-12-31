import FengWangKac.BoltzmannHSLwqAsymptotic

/-! # The unregularized limiting BBGKY equations -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace ParticleFI

open MeasureTheory
open scoped ContDiff ENNReal

variable {n : ℕ} {i j : Fin n} {V W : Configuration n} {p : Pair} {σ e d : Direction}
variable {F G H : Configuration n → ℝ} {x y z : State n} {C : Set (State n)}
variable {b : Angular} {γ ε δ Λ c h s t a r M K L : ℝ}

variable {τ u ν₀ l D : ℝ} {β : ℝ → ℝ}
variable {f g q : C(Direction, ℝ)} {R : Orthogonal}

variable {P : ℝ → SphereOperator} {ξ η v w u₀ : Velocity}
variable {A : Velocity →L[ℝ] Velocity} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

variable {α β₀ : ℝ} {π₀ : Equiv.Perm (Fin n)}

namespace Marginal
open LongTime KacFisherPropagation

variable {k : ℕ} {ι : Fin k ↪ Fin n} {i₀ j₀ : Fin k} {X₀ Y₀ : Configuration k}
variable {P₀ Q₀ : Configuration k → ℝ} {Y : Configuration n → Velocity}
variable {C₀ A₀ I : ℝ} {f₀ : Velocity → ℝ}

variable {Z : ∀ n, ℝ → State n} {φ : ℕ → ℕ}
variable {U : ∀ k, ℝ → Configuration k → ℝ}

theorem Limit.law (hu : Limit Z φ U) (hz : Chain b γ f₀ I Z) (k : ℕ) (ht : 0 ≤ t) :
    FisherLaw (U k t) I := (hu.converges hz k ht).closed

theorem Limit.equation (hu : Limit Z φ U) (hz : Chain b γ f₀ I Z)
    (hs : 0 ≤ s) (ht : s ≤ t)
    (hr : ContDiff ℝ 2 P₀) (hl : Lip P₀ L) (hM : ∀ V, ‖P₀ V‖ ≤ M) :
    IntervalIntegrable (fun r => external (full b γ) (U (k+1) r) P₀) volume s t ∧
    expect (U k t) P₀ - expect (U k s) P₀ =
      ∫ r in s..t, external (full b γ) (U (k+1) r) P₀ := by
  let μ := volume.restrict (Ioc s t)
  let X (j : ℕ) (r : ℝ) := drift (full b γ) (φ j) (block Z k (φ j) r)
    (block Z (k+1) (φ j) r) P₀
  let Y (r : ℝ) := external (full b γ) (U (k+1) r) P₀
  let C := k * price b L I
  have hi : Integrable (fun _ => C) μ := integrableOn_const (by simp [Real.volume_Ioc])
  have hm : ∀ᶠ j in atTop, AEStronglyMeasurable (X j) μ := by
    filter_upwards [large hu.strict k] with j hj
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp
      (hz.bbgky hj.1 hj.2 hs ht hr hl hM).1).aestronglyMeasurable
  have hd : ∀ᶠ j in atTop, ∀ᵐ r ∂μ, ‖X j r‖ ≤ C := by
    filter_upwards [large hu.strict k] with j hj
    filter_upwards [ae_restrict_mem (measurableSet_Ioc (a := s) (b := t))] with r h₀
    have h₁ := hs.trans h₀.1.le
    exact drift_bound (hz.member hj.1 (Nat.le_of_succ_le hj.2) h₁)
      (hz.member hj.1 hj.2 h₁) hz.first hz.soft hl hj.1 hj.2
  have he : ∀ᵐ r ∂μ, Tendsto (fun j => X j r) atTop (𝓝 (Y r)) := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioc (a := s) (b := t))] with r h₀
    exact hu.drift_limit hz (hs.trans h₀.1.le) hl
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht,intervalIntegral.integral_of_le ht]
  have hh := tendsto_integral_filter_of_dominated_convergence _ hm hd hi he
  have hy : AEStronglyMeasurable Y μ := by
    obtain ⟨N,hN⟩ := eventually_atTop.mp hm
    refine aestronglyMeasurable_of_tendsto_ae (f := fun j => X (N+j)) atTop
      (fun j => hN _ (Nat.le_add_right N j)) ?_
    filter_upwards [he] with r hr'
    exact hr'.comp (tendsto_atTop_mono (f := id) (g := fun j => N+j)
      (fun j => Nat.le_add_left j N) tendsto_id)
  refine ⟨hi.mono' hy ?_,?_⟩
  · filter_upwards [ae_restrict_mem (measurableSet_Ioc (a := s) (b := t))] with r h₀
    exact external_bound (hu.law hz _ (hs.trans h₀.1.le)) hz.first hz.soft hl
  have hu₁ := (hu.converges hz k (hs.trans ht)).test hl.cont.measurable hM
  have hu₂ := (hu.converges hz k hs).test hl.cont.measurable hM
  refine tendsto_nhds_unique_of_eventuallyEq (hu₁.sub hu₂) hh ?_
  filter_upwards [large hu.strict k] with j hj
  rw [(hz.bbgky hj.1 hj.2 hs ht hr hl hM).2,intervalIntegral.integral_of_le ht]


end Marginal
end ParticleFI
end FengWangKac.Boltzmann
