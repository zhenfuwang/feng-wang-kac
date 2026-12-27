import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.Instances.Rat

/-! # A countable test for a derivative on continuous paths -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology

namespace FengWangKac.Boltzmann

variable {a b t d M R : ℝ} {u g : ℝ → ℝ}

def rationalPunctured : Filter ℚ :=
  comap (fun q : ℚ => (q:ℝ)) (𝓝[≠] (0:ℝ))

instance : rationalPunctured.IsCountablyGenerated := by
  unfold rationalPunctured
  infer_instance

theorem rational_limit (hc : ∀ᶠ x in 𝓝[≠] (0:ℝ), ContinuousAt g x)
    (h : Tendsto (fun q : ℚ => g q) rationalPunctured (𝓝 d)) :
    Tendsto g (𝓝[≠] (0:ℝ)) (𝓝 d) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have he := Metric.tendsto_nhds.mp h _ (half_pos hε)
  rw [rationalPunctured,eventually_comap,eventually_nhdsWithin_iff] at he
  have hh := eventually_eventually_nhds.mpr he
  filter_upwards [hh.filter_mono nhdsWithin_le_nhds,hc,self_mem_nhdsWithin] with x hx hg hx'
  by_contra! hn
  have ho : ∀ᶠ y in 𝓝 x, ε/2 < dist (g y) d :=
    (hg.dist continuousAt_const).eventually (lt_mem_nhds ((half_lt_self hε).trans_le hn))
  have hr : ∃ᶠ y in 𝓝 x, y ∈ range (fun q : ℚ => (q:ℝ)) :=
    mem_closure_iff_frequently.mp (Rat.denseRange_cast x)
  obtain ⟨y,⟨q,rfl⟩,hy,hy',hy''⟩ :=
    (hr.and_eventually (hx.and (ho.and (isOpen_ne_fun continuous_id continuous_const
      |>.mem_nhds (show id x ≠ (0:ℝ) from hx'))))).exists
  exact (hy hy'' q rfl).not_ge hy'.le

def RationalDerivative (u : ℝ → ℝ) (d t : ℝ) : Prop :=
  Tendsto (fun q : ℚ => (q:ℝ)⁻¹ * (u (t+q)-u t)) rationalPunctured (𝓝 d)

theorem rational_of_derivative (hd : HasDerivAt u d t) : RationalDerivative u d t := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hd
  exact hd.comp (tendsto_comap : Tendsto (fun q : ℚ => (q:ℝ)) rationalPunctured (𝓝[≠] 0))

theorem derivative_of_rational (hc : ∀ᶠ s in 𝓝 t, ContinuousAt u s)
    (hd : RationalDerivative u d t) : HasDerivAt u d t := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine rational_limit ?_ hd
  have hh : Tendsto (fun x : ℝ => t + x) (𝓝[≠] 0) (𝓝 t) := by
    have h0 : Tendsto (fun x : ℝ => x) (𝓝[≠] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using h0.const_add t
  filter_upwards [hh.eventually hc,self_mem_nhdsWithin] with x hx hn
  exact (continuousAt_id.inv₀ hn).smul
    ((hx.comp (continuousAt_const.add continuousAt_id)).sub continuousAt_const)

end FengWangKac.Boltzmann
