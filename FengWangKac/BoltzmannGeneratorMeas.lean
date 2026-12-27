import FengWangKac.BoltzmannAngularLimit

/-! # Measurability of the cutoff and limiting generators -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann

variable {n : ℕ} {i j : Fin n} {V : Configuration n} {p : Pair} {z u : Velocity}
  {σ τ : Direction} {r s : ℝ}

variable {b : Angular} {γ ε C : ℝ} {G : Configuration n → ℝ}

theorem measurable_step (W : Rate) (i j : Fin n) (hg : Measurable G) :
    Measurable (step W i j G) := by
  have hm : Measurable (fun x : Attempt n =>
      W (event i j x) * (G (collide i j x.1 x.2) - G x.1)) :=
    (W.measurable.comp (continuous_event i j).measurable).mul
      ((hg.comp (continuous_collide i j).measurable).sub (hg.comp measurable_fst))
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem measurable_master (W : Rate) (hg : Measurable G) : Measurable (master W G) := by
  unfold master pairs
  refine measurable_const.mul (Finset.measurable_sum _ fun i _ =>
    Finset.measurable_sum _ fun j _ => ?_)
  by_cases h : i < j
  · simp only [if_pos h]
    exact measurable_step W _ _ hg
  simp only [if_neg h]
  exact measurable_const

theorem measurable_generator (hb : b.Folded) (hγ : γ ≤ 0) (hg : TestBound G C) :
    Measurable (generator b γ G) :=
  measurable_of_tendsto_metrizable' (f := fun ε => master (cutoff b γ ε) G) (𝓝[>] (0:ℝ))
    (fun _ => measurable_master _ hg.smooth.continuous.measurable)
    (tendsto_pi_nhds.mpr (generator_limit hb hγ hg))

end FengWangKac.Boltzmann
