import FengWangKac.BoltzmannPacketLogWindow
import FengWangKac.BoltzmannDominated

/-! # Time continuity of the projection for any rate with bounded frequency -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Packets.Dynamic
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J J' : ℝ → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}

theorem product_time (h : LogSolution b γ u T c C a A L) (p : Pair) :
    ContinuousOn (fun t => product (u t) (u t) p) (Icc 0 T) :=
  (h.continuous_time _).mul (h.continuous_time _)

theorem generator_time (h : LogSolution b γ u T c C a A L) (hw : W.pair.Bounded K)
    (p : Pair) : ContinuousOn (fun t => W.pair.generator (product (u t) (u t)) p) (Icc 0 T) := by
  have hi : Integrable (fun σ => W (p,σ)) surface := hw.integrable p
  simp only [Jump.generator,Jump.move,Rate.pair_target]
  refine continuousOn_of_dominated ?_ ?_ (hi.mul_const (C^2*pairBell a p)) ?_
  · intro t ht
    have hm := (h.slice t ht).continuous.measurable
    have hp : Measurable (product (u t) (u t)) :=
      (hm.comp measurable_fst).mul (hm.comp measurable_snd)
    exact ((W.measurable.comp measurable_prodMk_left).mul
      ((hp.comp (continuous_outgoing.measurable.comp measurable_prodMk_left)).sub
        measurable_const)).aestronglyMeasurable
  · intro t ht
    have hf := (h.slice t ht).density
    have hg := (h.slice t ht).bounds
    filter_upwards with σ
    rw [norm_mul,Real.norm_of_nonneg (W.pair.nonneg _)]
    refine mul_le_mul_of_nonneg_left ?_ (W.nonneg _)
    rw [Real.norm_eq_abs,abs_le]
    exact ⟨neg_le_sub_iff_le_add.mpr ((hg.pair_upper p).trans
      (le_add_of_nonneg_left (product_pos hf _).le)),
      (sub_le_self _ (product_pos hf p).le).trans (hg.outgoing_upper (p,σ))⟩
  exact ae_of_all _ fun _ => continuousOn_const.mul ((product_time h _).sub (product_time h _))

theorem projection_time (h : LogSolution b γ u T c C a A L) (hw : W.pair.Bounded K)
    (v : Velocity) : ContinuousOn (fun t => projection W (u t) v) (Icc 0 T) := by
  have hc : ContinuousOn (fun t => Q W (u t) (u t) v) (Icc 0 T) := by
    refine continuousOn_of_dominated ?_ ?_
      ((gaussian_integrable_velocity h.initial.bounds.decay).const_mul (K*C^2)) ?_
    · intro t ht
      exact ((pair_generator_meas W (h.slice t ht).continuous.measurable).comp
        measurable_prodMk_left).aestronglyMeasurable
    · intro t ht
      have hg := (h.slice t ht).bounds
      filter_upwards with w
      refine (hg.pair_generator (h.slice t ht).density hw (v,w)).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left (pairBell_right hg.decay (v,w))
        (mul_nonneg hw.nonneg (sq_nonneg _))
    exact ae_of_all _ fun w => generator_time h hw (v,w)
  refine (hc.div (h.continuous_time v) fun t ht => ((h.slice t ht).density.pos v).ne').congr ?_
  exact fun t ht => projection_eq (h.slice t ht).density W v

end Packets.Dynamic

end FengWangKac.Boltzmann
