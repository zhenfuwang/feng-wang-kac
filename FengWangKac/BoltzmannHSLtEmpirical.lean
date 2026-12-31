import FengWangKac.BoltzmannHSLtVariance

/-! # Pair convergence is equivalent to empirical concentration -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.PairLimit
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory LongTime Appendix
open Sharp.Sobolev

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ} {e e' : Direction} {b₁ b₂ b' : Angular}
variable {ν₁ ν₂ D₁ D₂ l₁ l₂ : ℝ} {β₁ β₂ : ℝ → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ}
variable {q : ℝ → Velocity → ℝ} {γ' : ℝ}
variable {G J H : Velocity → Velocity} {Gs : ℕ → Velocity → Velocity}
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable {μ : Measure Ω} {μ' : Measure Ω'}
variable {V W : Ω → Velocity} {Vs Ws : ℕ → Ω → Velocity}
variable {𝒰 : Ultrafilter ℕ}

variable {φ : ℕ → ℕ} {ψ : Velocity → ℝ}


open Appendix.Regularized Viscosity
open Partial.Smoothing
variable {P : Scheme b γ f} {Z : ∀ n, ℝ → State n}
variable {J₁ J₂ : Pair → ℝ} {X₁ X₂ : Configuration n → ℝ} {i₁ i₂ : Fin n}

variable {W₀ : Rate} {F F' : Event → ℝ} {X₀ : Spin}
variable {V₀ : Event} {M₀ : ℝ≥0∞}


theorem EmpiricalL2.concentrates (h : EmpiricalL2 Z u s)
    (hz : ProbabilityFamily (family Z s)) : EmpiricalConvergence (family Z s) (u s) := by
  intro ψ hc hb ε hε
  have hl := (h ψ hc hb).div_const (ε^2)
  rw [zero_div] at hl
  refine squeeze_zero' ?_ ?_ hl
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact Empirical.probability_nonneg (hz n hn).1 _
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  exact Empirical.probability_le (hz n hn).1
    (Integrable.of_integral_ne_zero ((hz n hn).2.trans_ne one_ne_zero)) hc hb _ hε

theorem empirical_to_pair (hu : PositiveDensity (u s)) (hm : Measurable (u s))
    (hf : LogSlice f c C a A L) (hb : b.Folded) (hγ : VerySoft γ) (hs : 0 ≤ s)
    (h : EmpiricalConvergence (family (particles hf hb hγ) s) (u s)) :
    PairConvergence (particles hf hb hγ) u s := by
  obtain ⟨hp,hx⟩ := family_law hf hb hγ hs
  exact weak_marginal_pair (fun n hn => LongTime.law hf hb hγ hn hs)
    hf.bounds.upper_pos hf.bounds.decay hu hm hp
    ((weakChaos_iff_empirical hp hu hx).mpr h 2 (by decide))

theorem weak_iff_empirical (hu : PositiveDensity (u s)) (hm : Measurable (u s))
    (hf : LogSlice f c C a A L) (hb : b.Folded) (hγ : VerySoft γ) (hs : 0 ≤ s) :
    WeakPairConvergence (particles hf hb hγ) u s ↔
      EmpiricalConvergence (family (particles hf hb hγ) s) (u s) := by
  constructor
  · intro h
    exact (h.variance hu hf.bounds.upper_pos hf.bounds.decay
      (fun n hn => LongTime.law hf hb hγ hn hs)).concentrates (family_law hf hb hγ hs).1
  exact fun h => (empirical_to_pair hu hm hf hb hγ hs h).weak

theorem pair_iff_empirical (hu : PositiveDensity (u s)) (hm : Measurable (u s))
    (hf : LogSlice f c C a A L) (hb : b.Folded) (hγ : VerySoft γ) (hs : 0 ≤ s) :
    PairConvergence (particles hf hb hγ) u s ↔
      EmpiricalLawConvergence (family (particles hf hb hγ) s) hu := by
  rw [empiricalLaw_iff (family_law hf hb hγ hs).1 hu]
  exact ⟨fun h => (weak_iff_empirical hu hm hf hb hγ hs).mp h.weak,
    empirical_to_pair hu hm hf hb hγ hs⟩

theorem weak_iff_variance (hu : PositiveDensity (u s)) (hm : Measurable (u s))
    (hf : LogSlice f c C a A L) (hb : b.Folded) (hγ : VerySoft γ) (hs : 0 ≤ s) :
    WeakPairConvergence (particles hf hb hγ) u s ↔ EmpiricalL2 (particles hf hb hγ) u s := by
  exact ⟨fun h => h.variance hu hf.bounds.upper_pos hf.bounds.decay
    (fun n hn => LongTime.law hf hb hγ hn hs),fun h =>
      (weak_iff_empirical hu hm hf hb hγ hs).mpr (h.concentrates (family_law hf hb hγ hs).1)⟩

end Continuation.PairLimit
end FengWangKac.Boltzmann
