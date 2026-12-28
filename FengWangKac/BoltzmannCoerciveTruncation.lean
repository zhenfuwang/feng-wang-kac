import FengWangKac.BoltzmannCoerciveDual

/-! # Simultaneous truncation of the entropy and the limiting collision invariant -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace HardRelaxation
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x y z x' y' z' U B' N P Q Y₀ η δ₀ μ₀ ξ ρ θ₀ h₀ k₀ : ℝ}
variable {u₀ u₁ v₀ v₁ w₀ w₁ z₀ z₁ : ℝ} {e : Event} {h : Velocity → ℝ}
variable {zv : Velocity} {seq : ℕ → Velocity → ℝ}
open Metric
variable {U₀ : Orthogonal} {T₀ T₁ T₂ : Velocity → Velocity} {w' v' z'v : Velocity}
variable {κ : Velocity → ℝ} {φ : ℕ → ℕ} {μ' : Measure Pair}
variable {scale : ℕ → ℝ} {seq' : ℕ → Velocity → ℝ}

namespace Converges
variable (d : Converges c C a A g seq scale h)
include d

theorem outer_int (R : ℝ) : Integrable (outer C a R h) :=
  d.gaussian_square.indicator measurableSet_ball.compl

theorem outer_zero :
    Tendsto (fun R => ∫ v, outer C a R h v) atTop (𝓝 0) := by
  rw [← show (∫ _v : Velocity, (0:ℝ)) = 0 by simp]
  refine tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall
    fun R => (d.outer_int R).aestronglyMeasurable) ?_ d.gaussian_square.norm ?_
  · refine Eventually.of_forall fun R => ae_of_all _ fun v => ?_
    apply norm_indicator_le_norm_self
  refine ae_of_all _ fun v => tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop ‖v‖] with R hR
  exact (indicator_of_notMem (notMem_compl_iff.mpr
    (show v ∈ ball (0:Velocity) R by simpa [mem_ball] using hR)) _).symm

theorem radius :
    ∃ R, Absorbs c C a A R ∧ (∫ v, outer C a R h v) < 1/16 := by
  have hg := (d.trial 0).base
  have he := (remainder_vanishes c C A hg.decay).eventually
    (gt_mem_nhds (half_pos (tailCoefficient_pos hg)))
  have ht := d.outer_zero.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/16))
  obtain ⟨R,hR,hh,h₁⟩ := ((eventually_ge_atTop 2).and (he.and ht)).exists
  exact ⟨R,⟨hR,by linarith only [show remainderFactor c C a A R < _ from hh]⟩,h₁⟩

end Converges

end HardRelaxation

end FengWangKac.Boltzmann
