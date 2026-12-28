import FengWangKac.BoltzmannAppendixSplit

/-! # The mixed collision estimate in L1 for very soft potentials -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x₀ y₀ z ξ η : Velocity} {h h₀ g₀ f₀ : Velocity → ℝ}
variable {D' U U' V₀ B' σ₀ σ₁ α₀ L₀ L₁ L₂ R₀ t₀ T₀ : ℝ}
variable {k₀ m₀ j₀ : ℕ} {u₀ : ℝ → Velocity → ℝ}

open Decay

theorem cutoff_mixed (hf : Second 8 f L) (hn : ∀ v, 0 ≤ f v) (hg : Second 8 g M)
    (hγ : VerySoft γ) (he : GoodCut b ε) (hm : Measurable ψ) (hp : ∀ v, ‖ψ v‖ ≤ 1) :
    (∫ v, ψ v * Q (cutoff b γ ε) f g v) ≤ mixedPrice b γ L * ∫ v, |g v| := by
  have hw := cutoff_frequency he.folded hγ.nonpos he.range.1 he.range.2
  have hi := hf.integrable (by decide)
  obtain ⟨g₁,g₂,h₁,h₂,hd,ha⟩ := split_input hg
  rw [test_split hw hi (hg.integrable (by decide)) h₁.integrable h₂.integrable hd hm hp]
  simp_rw [ha]
  rw [integral_add h₁.integrable h₂.integrable,mul_add]
  refine (le_abs_self _).trans ((abs_sub _ _).trans (add_le_add ?_ ?_))
  · exact (test_le hw hi h₁.integrable hp).trans (cutoff_absolute hf hn h₁ hγ he)
  exact (test_le hw hi h₂.integrable hp).trans (cutoff_absolute hf hn h₂ hγ he)

theorem mixed (hf : Second 8 f L) (hn : ∀ v, 0 ≤ f v) (hb : b.Folded) (hγ : VerySoft γ) :
    MixedBound (full b γ) f (mixedPrice b γ L) := by
  intro g M hg
  have hs := sign_test (collision_meas (full b γ) hf.continuous.measurable
    hg.continuous.measurable)
  simp_rw [← hs.exact_value]
  apply le_of_tendsto (tested_limit (k₀ := 4) hf hg hb hγ le_rfl hs.meas hs.bound)
  filter_upwards [eventually_good_cut hb] with ε he
  rw [cutoff_collision he hγ hf.continuous hg.continuous]
  exact cutoff_mixed hf hn hg hγ he hs.meas hs.bound

theorem stability (hu : Path b γ u T L) (hq : Path b γ q T M) (hb : b.Folded)
    (hγ : VerySoft γ) :
    velocityL1 (u T) (q T) ≤ velocityL1 (u 0) (q 0)*exp (mixedPrice b γ M*T) :=
  hu.comparison hq hb hγ
    (mixedPrice_nonneg b γ (hq.second 0 (left_mem_Icc.mpr hq.time)).nonneg)
    (fun t ht => mixed (hq.second t ht) (hq.nonneg t ht) hb hγ)

end Appendix

end FengWangKac.Boltzmann
