import FengWangKac.BoltzmannDynamicProjection

/-! # Continuity of the marginal correction along a conditioned particle flow -/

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

theorem marginal_time (h : LogSolution b γ u T c C a A L) (hn : 2 ≤ n)
    (hw : W.pair.Bounded K) (hw' : W'.pair.Bounded K')
    (hs : Sector S R) (hx : Band volume S d M x) (k : Fin n) :
    ContinuousOn (fun t => marginalMean ((particleForm hn hw).flow t x) k (projection W' (u t)))
      (Icc 0 T) := by
  let P := collisionBound C a K' / gaussianFloor c A R
  let X := fun t => (particleForm hn hw).flow t x
  intro t ht
  have hi : Integrable (S.indicator (fun _ => M*P)) :=
    (integrable_indicator_iff hs.measurable).mpr (integrableOn_const hs.finite)
  have he : Tendsto X (𝓝[Icc 0 T] t) (𝓝 (X t)) :=
    ((particleForm hn hw).continuous x).continuousWithinAt
  refine dominated_test he (G := fun s V => projection W' (u s) (V k))
    (g := fun V => projection W' (u t) (V k)) hi ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with s hs'
    have hf := h.slice s hs'
    exact ((measurable_projection hf.density hf.continuous.measurable W').comp
      (measurable_pi_apply k)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with s hs'
    have hy := hs.flow_band hn hw hx hs'.1
    have hf := h.slice s hs'
    filter_upwards [hy.bounds,hy.dominated] with V hv hu
    by_cases hm : V ∈ S
    · rw [indicator_of_mem hm] at hu ⊢
      rw [norm_mul,Real.norm_eq_abs (projection _ _ _)]
      exact mul_le_mul hu (hf.bounds.local_projection hf.density hw' (hs.bounded V hm k))
        (abs_nonneg _) (hx.floor.le.trans hx.order)
    rw [indicator_of_notMem hm]
    change ‖((particleForm hn hw).flow s x) V * _‖ ≤ _
    rw [hv.2 hm,zero_mul,norm_zero]
  exact ae_of_all _ fun V => projection_time h hw' (V k) t ht

end Packets.Dynamic

end FengWangKac.Boltzmann
