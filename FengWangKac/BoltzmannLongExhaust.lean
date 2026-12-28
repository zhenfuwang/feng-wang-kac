import FengWangKac.BoltzmannLongRoot

/-! # Convergence of the square-root energies under smooth exhaustion -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace LongTime
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}

theorem truncation_bound (hg : ContDiff ℝ 1 g)
    (hK : ∀ R : ℝ, 0 < R → ∀ v, ‖fderiv ℝ (fluxCutoff R) v‖ ≤ K)
    (j : ℕ) (v : Velocity) :
    ‖energyDensity (truncated j g) v‖ ≤ 2*(energyDensity g v+K^2*‖g v‖^2) := by
  have hh := hK (j+1) (by positivity) v
  have hn : ‖fderiv ℝ (truncated j g) v‖ ≤ ‖fderiv ℝ g v‖ + ‖g v‖*K := by
    rw [truncated_derivative hg]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Sharp.First.cutoff,
      Real.norm_of_nonneg (fluxCutoff_nonneg _ _)]
    exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (fluxCutoff_le_one _ _))
      (mul_le_mul_of_nonneg_left hh (norm_nonneg _))
  rw [energyDensity,Real.norm_of_nonneg (sq_nonneg _),energyDensity]
  exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans (by
    linarith only [sq_nonneg (‖fderiv ℝ g v‖ - ‖g v‖*K)])

theorem energy_limit (hg : ContDiff ℝ 1 g) (hi : Integrable (fun v => ‖g v‖^2))
    (he : Integrable (energyDensity g)) :
    Tendsto (fun j => ∫ v, energyDensity (truncated j g) v) atTop
      (𝓝 (∫ v, energyDensity g v)) := by
  obtain ⟨K,_,hK⟩ := fluxCutoff_uniform
  refine tendsto_integral_of_dominated_convergence
    (fun v => 2*(energyDensity g v+K^2*‖g v‖^2))
    (fun j => (((truncated_c1 hg j).continuous_fderiv le_rfl).norm.pow 2).aestronglyMeasurable)
    ((he.add (hi.const_mul (K^2))).const_mul 2)
    (fun j => ae_of_all _ (truncation_bound hg hK j)) ?_
  filter_upwards with v
  exact tendsto_const_nhds.congr' ((truncated_eventually hg v).mono fun _ hj => hj.2.symm)

theorem sixth_limit (hg : ContDiff ℝ 1 g) (hi : Integrable (fun v => ‖g v‖^6)) :
    Tendsto (fun j => ∫ v, ‖truncated j g v‖^6) atTop (𝓝 (∫ v, ‖g v‖^6)) := by
  refine tendsto_integral_of_dominated_convergence (fun v => ‖g v‖^6)
    (fun j => ((truncated_c1 hg j).continuous.norm.pow 6).aestronglyMeasurable)
    hi (fun j => ae_of_all _ fun v => ?_) ?_
  · rw [Real.norm_of_nonneg (by positivity)]
    apply pow_le_pow_left₀ (norm_nonneg _)
    rw [truncated,Pi.mul_apply,norm_mul,Sharp.First.cutoff,
      Real.norm_of_nonneg (fluxCutoff_nonneg _ _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (fluxCutoff_le_one _ _)
  filter_upwards with v
  apply tendsto_const_nhds.congr'
  filter_upwards [truncated_eventually hg v] with j hj
  rw [hj.1]

end LongTime

end FengWangKac.Boltzmann
