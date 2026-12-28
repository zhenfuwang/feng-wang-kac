import FengWangKac.BoltzmannAppendixSecond

/-! # Dissipation in the first argument of the bilinear collision operator -/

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

/-- A bounded measurable test attaining the absolute value on the given density difference. -/
structure SignTest (h ψ : Velocity → ℝ) : Prop where
  meas : Measurable ψ
  bound : ∀ v, ‖ψ v‖ ≤ 1
  exact_value : ∀ v, ψ v * h v = |h v|

theorem SignTest.le (hp : SignTest h ψ) (v : Velocity) (x : ℝ) : ψ v * x ≤ |x| := by
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) ((Real.norm_eq_abs _).symm.trans_le (hp.bound v))

theorem SignTest.cut (hp : SignTest h ψ) (hw : W.pair.Bounded K) (hi : Integrable h)
    (hf : Integrable f) (hn : ∀ v, 0 ≤ f v) :
    (∫ v, ψ v * Q W h f v) ≤ 0 := by
  rw [(first_change hw hi hf hp.meas hp.bound).2]
  refine integral_nonpos fun x => ?_
  rw [firstChange,product,← mul_assoc,sub_mul,hp.exact_value]
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr <| hp.le _ _) (hn _)

theorem tested_limit (hf : Second (2*k₀) f L) (hg : Second (2*k₀) g M)
    (hb : b.Folded) (hγ : VerySoft γ) (hk : 4 ≤ k₀)
    (hm : Measurable ψ) (hu : ∀ v, ‖ψ v‖ ≤ 1) :
    Tendsto (fun ε => ∫ v, ψ v * collision (cutoff b γ ε) f g v)
      (𝓝[>] (0:ℝ)) (𝓝 (∫ v, ψ v * collision (full b γ) f g v)) := by
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_
    ((tail_int hk).const_mul (L*M*price k₀ b γ)) ?_
  · exact Eventually.of_forall fun ε => ((hf.collision_int hg hb hγ
      (cutoff_le b γ ε) hk).bdd_mul hm.aestronglyMeasurable ⟨1,hu⟩).aestronglyMeasurable
  · refine Eventually.of_forall fun ε => ae_of_all _ fun v => ?_
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hu v)).trans
      ((Real.norm_eq_abs _).trans_le (hf.collision_bound hg hb hγ (cutoff_le b γ ε) hk v))
  exact ae_of_all _ fun v => (hf.collision_limit hg hb hγ hk v).const_mul _

theorem SignTest.dissipative (hp : SignTest h ψ) (hh : Second (2*k₀) h L)
    (hf : Second (2*k₀) f M) (hn : ∀ v, 0 ≤ f v) (hb : b.Folded)
    (hγ : VerySoft γ) (hk : 4 ≤ k₀) :
    (∫ v, ψ v * collision (full b γ) h f v) ≤ 0 := by
  apply le_of_tendsto (tested_limit hh hf hb hγ hk hp.meas hp.bound)
  filter_upwards [eventually_good_cut hb] with ε he
  rw [cutoff_collision he hγ hh.continuous hf.continuous]
  exact hp.cut (cutoff_frequency hb hγ.nonpos he.range.1 he.range.2)
    (hh.integrable (by omega)) (hf.integrable (by omega)) hn

end Appendix

end FengWangKac.Boltzmann
