import FengWangKac.BoltzmannDecayCutoff

/-! # Conservation of the full collision integral without a positivity assumption -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


namespace Decay
open Sums
open scoped ContDiff
variable {b : Angular} {β : ℝ → ℝ} {γ C D A B K L M R r t s a c T θ l ν : ℝ}
variable {i j k m n : ℕ} {f g h u₀ : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {v w x y z δ η ξ ζ : Velocity} {p q : Pair} {σ : Direction} {W : Rate}
variable {F G H : Pair → ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem Second.integrable (hf : Second k f L) (hk : 4 ≤ k) : Integrable f :=
  ((tail_int hk).const_mul L).mono' hf.continuous.aestronglyMeasurable
    (ae_of_all _ fun v => (Real.norm_eq_abs _).trans_le (hf.value v))

theorem Second.zero_mass (hf : Second (2*k) f L) (hg : Second (2*k) g M)
    (hb : b.Folded) (hγ : VerySoft γ) (hk : 4 ≤ k) :
    (∫ v, collision (full b γ) f g v) = 0 := by
  have hi : Tendsto (fun s => ∫ v, collision (cutoff b γ s) f g v) (𝓝[>] (0:ℝ))
      (𝓝 (∫ v, collision (full b γ) f g v)) := by
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_
      ((tail_int hk).const_mul (L*M*price k b γ)) ?_
    · exact Eventually.of_forall fun s =>
        (hf.collision_int hg hb hγ (cutoff_le b γ s) hk).aestronglyMeasurable
    · exact Eventually.of_forall fun s => ae_of_all _ fun v =>
        (Real.norm_eq_abs _).trans_le (hf.collision_bound hg hb hγ (cutoff_le b γ s) hk v)
    exact ae_of_all _ (hf.collision_limit hg hb hγ hk)
  refine tendsto_nhds_unique hi (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_good_cut hb] with s hs
  rw [cutoff_collision hs hγ hf.continuous hg.continuous]
  exact (Q_mass (hs.part hγ).bounded (hf.integrable (by omega))
    (hg.integrable (by omega))).symm

theorem ClassicalFlow.integrable (h : ClassicalFlow b γ u T L) (ht : t ∈ Icc (0:ℝ) T) :
    Integrable (u t) := (h.second ht).integrable (by decide)

theorem ClassicalFlow.mass_continuous (h : ClassicalFlow b γ u T L) :
    ContinuousOn (fun t => ∫ v, u t v) (Icc 0 T) := by
  refine continuousOn_of_dominated (fun t ht => (h.integrable ht).aestronglyMeasurable)
    (fun t ht => ae_of_all _ ((h.smooth t ht).value))
    ((tail_int (by decide : 4 ≤ 24)).const_mul L) ?_
  exact ae_of_all _ fun v t ht => (h.equation t ht v).continuousWithinAt

end Decay

end FengWangKac.Boltzmann
