import FengWangKac.BoltzmannHSUawDual

/-! # The low-density selector and its admissibility at a fixed smoothing scale -/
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

def selector (g f h : Velocity → ℝ) (M τ : ℝ) (y : Velocity) :=
  active M τ (f y) (spread g h y)

def selected (g f h : Velocity → ℝ) (M τ : ℝ) := pull g (selector g f h M τ)

theorem Smoothing.selector_unit (hg : Smoothing g K 1) (hf : Measurable f)
    (hh : Measurable h) (M τ : ℝ) : UnitTest (selector g f h M τ) :=
  ⟨(active_cont M τ).measurable.comp (hf.prodMk (hg.spread_meas hh)),fun _ => active_range _ _ _ _⟩

theorem Smoothing.selected_unit (hg : Smoothing g K 1) (hf : Measurable f)
    (hh : Measurable h) (M τ : ℝ) : UnitTest (selected g f h M τ) :=
  hg.unit (hg.selector_unit hf hh M τ)

theorem Smoothing.selector_integrable (hg : Smoothing g K 1) (hf : Density f)
    (hh : Density h) (hM : 0 < M) (hl : 0 < τ) :
    Integrable (selector g f h M τ) := by
  have ha := hg.selector_unit hf.measurable hh.measurable M τ
  refine (hf.integrable.abs.const_mul τ⁻¹).mono' ha.meas.aestronglyMeasurable
    (ae_of_all _ fun y => ?_)
  rw [Real.norm_of_nonneg (ha.range _).1]
  exact active_bound hM hl _ (hg.spread_range hh y).1

theorem select_admissible (hf : Density f) (hh : Density h)
    (hi : InverseBound f K) (hM : 0 < M) (hl : 0 < τ) (hd : 0 < δ) (n : ℕ) :
    Admissible n h (selector (kernel (n+1) δ) f h M τ) δ (4*K) (2*M) := by
  have hg := smoothing_kernel (n+1) hd
  have ha := hg.selector_unit hf.measurable hh.measurable M τ
  have hx (y) := active_low hM hl (hf.nonneg y) (hg.spread_range hh y).1
  exact ⟨ha,low_condition hh ha hi hd (fun y => (hx y).1),by positivity,fun y => (hx y).2⟩

theorem selected_meas (Λ₀ : DeFinetti Y I) (hm : Measurable g) (hf : Measurable f)
    (M τ : ℝ) :
    Measurable (fun z : Sample × Velocity => selected g f (Λ₀.f z.1) M τ z.2) := by
  have ha : Measurable (fun z : (Sample × Velocity) × Velocity =>
      selector g f (Λ₀.f z.1.1) M τ z.2) :=
    (joint_observable Λ₀ hm hf (active_cont M τ)).comp
      (measurable_snd.prodMk measurable_fst.fst)
  exact ((ha.mul (hm.comp (measurable_snd.sub measurable_fst.snd))).stronglyMeasurable.integral_prod_right'
    (ν := volume)).measurable

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
