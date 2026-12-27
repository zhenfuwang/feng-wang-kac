import FengWangKac.BoltzmannAngularMajorant

/-! # The pointwise generator limit, including equal-velocity pairs -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann

variable {n : ℕ} {i j : Fin n} {V : Configuration n} {p : Pair} {z u : Velocity}
  {σ τ : Direction} {r s : ℝ}

variable {b : Angular} {γ ε C : ℝ} {G : Configuration n → ℝ}

theorem average_limit (hb : b.Folded) (γ : ℝ) (hg : TestBound G C)
    (h : i ≠ j) (V : Configuration n) :
    Tendsto (fun ε => average (cutoff b γ ε) i j G V)
      (𝓝[>] (0:ℝ)) (𝓝 (average (full b γ) i j G V)) := by
  unfold average
  refine Tendsto.const_mul _ (tendsto_integral_filter_of_dominated_convergence
    (angularBound b γ C (extract i j V)) ?_ ?_ (angularBound_integrable _ _ _ _) ?_)
  · filter_upwards with ε
    exact (((cutoff b γ ε).measurable.comp measurable_prodMk_left).mul
      (continuous_paired hg.smooth.continuous i j V).measurable).aestronglyMeasurable
  · exact Eventually.of_forall fun ε => ae_of_all _
      (angular_dom hb (cutoff_le b γ ε) hg h V)
  filter_upwards with σ
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_full hb γ (extract i j V,σ)] with ε he
  rw [he]

theorem step_limit (hb : b.Folded) (hγ : γ ≤ 0) (hg : TestBound G C)
    (h : i ≠ j) (V : Configuration n) :
    Tendsto (fun ε => step (cutoff b γ ε) i j G V)
      (𝓝[>] (0:ℝ)) (𝓝 (average (full b γ) i j G V)) := by
  refine (average_limit hb γ hg h V).congr' ?_
  filter_upwards [Ioc_mem_nhdsGT (half_pos pi_pos)] with ε he
  exact average_eq (cutoff_axial b γ ε) (cutoff_frequency hb hγ he.1 he.2) hg i j V

/-- The non-cutoff generator. The paired integral performs transverse cancellation
before integration against a potentially infinite angular measure. -/
def generator (b : Angular) (γ : ℝ) (G : Configuration n → ℝ) (V : Configuration n) :=
  ((n:ℝ)-1)⁻¹ * pairs (fun i j => average (full b γ) i j G V)

theorem generator_limit (hb : b.Folded) (hγ : γ ≤ 0) (hg : TestBound G C)
    (V : Configuration n) :
    Tendsto (fun ε => master (cutoff b γ ε) G V) (𝓝[>] (0:ℝ)) (𝓝 (generator b γ G V)) := by
  unfold master generator pairs
  refine Tendsto.const_mul _ (tendsto_finset_sum _ fun i _ =>
    tendsto_finset_sum _ fun j _ => ?_)
  by_cases hij : i < j
  · simp only [if_pos hij]
    exact step_limit hb hγ hg hij.ne V
  simp only [if_neg hij]
  exact tendsto_const_nhds

theorem cutoff_step_bound (hb : b.Folded) (hγ : γ ≤ 0) (hg : TestBound G C)
    (h : i ≠ j) (hε : 0 < ε) (he : ε ≤ π/2) (V : Configuration n) :
    ‖step (cutoff b γ ε) i j G V‖ ≤
      1/2 * (C * kinetic γ (speed (extract i j V)) * b.betaTwo) := by
  rw [← average_eq (cutoff_axial b γ ε) (cutoff_frequency hb hγ hε he) hg]
  exact average_bound hb (cutoff_le b γ ε) hg h V

end FengWangKac.Boltzmann
