import FengWangKac.SharpKernelTrace
import FengWangKac.SharpTailPath

/-! # Continuity of the first two derivatives of the mollified density -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac.Sharp

variable {L J K T B t : ℝ} {n : ℕ} {f g : Velocity → ℝ}
variable {u b : ℝ → Velocity → ℝ}
variable {l U G H h p : ℝ} {v x y : Velocity} {a : InitialBounds}

theorem initial_le_of_positive {g b : ℝ → ℝ} (hg : ContinuousOn g (Icc (0:ℝ) 1))
    (hb : ContinuousOn b (Icc (0:ℝ) 1)) (he : ∀ t, 0 < t → g t ≤ b t) : g 0 ≤ b 0 := by
  have hm : 𝓝[>] (0:ℝ) ≤ 𝓝[Icc 0 1] 0 :=
    le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
      (Icc_mem_nhdsGT zero_lt_one))
  have hz : (0:ℝ) ∈ Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  exact le_of_tendsto_of_tendsto ((hg 0 hz).tendsto.mono_left hm)
    ((hb 0 hz).tendsto.mono_left hm) (eventually_mem_nhdsWithin.mono fun t ht => he t ht)

namespace PowerData

variable (d : PowerData l U G H u)
    (hg : ContinuousOn (fun z : ℝ × Velocity => gradient (u z.1) z.2) (Ici 0 ×ˢ univ))

include d

theorem regular_one (t : ℝ) (ht : 0 ≤ t) : ContDiff ℝ 1 (u t) := by
  rcases ht.eq_or_lt with rfl|ht
  · exact d.initial
  exact (d.slice t ht).regular.of_le (by simp)

include hg

theorem smooth_gradient_trace (hh : 0 < h) (v : Velocity) :
    ContinuousOn (fun t => gradient (smooth h (u t)) v) (Icc (0:ℝ) 1) := by
  refine (kernel_trace (w := fun t => gradient (u t)) hg kernel_smooth.continuous
    kernel_compact h v).congr ?_
  intro t ht
  exact congrFun (gradient_smooth (d.regular_one t ht.1) hh) v

theorem smooth_second_trace (hh : 0 < h) (v x : Velocity) :
    ContinuousOn (fun t => fderiv ℝ (gradient (smooth h (u t))) v x) (Icc (0:ℝ) 1) := by
  refine (kernel_derivative_trace (w := fun t => gradient (u t)) hg hh v x).congr ?_
  intro t ht
  simp only [gradient_smooth (d.regular_one t ht.1) hh]

end PowerData

end FengWangKac.Sharp
