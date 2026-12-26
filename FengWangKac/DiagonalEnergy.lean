import FengWangKac.DiagonalEnergyMajorant
import FengWangKac.IMSDissipation

/-!
# Vanishing collision energy of the diagonal cutoff

The diagonal cutoff converges to one off the collision set. At every
configuration its gradient eventually vanishes. The mixed-separation
estimate yields a common integrable bound on any compact set, so the
collision energies converge to zero in the local integral.
-/

noncomputable section
open MeasureTheory Filter
open scoped ContDiff Topology

namespace FengWangKac

variable {N : ℕ} {K : Set (Configuration N)}

/-- At a fixed configuration a sufficiently fine cutoff is either zero
or one, both global extremal values. -/
theorem diagonalCutoff_gradient_eventually_zero (V : Configuration N) :
    ∀ᶠ n in atTop, ∀ i, particleGradient (diagonalCutoff n) i V = 0 := by
  by_cases h : Function.Injective V
  · filter_upwards [diagonalCutoff_eventually_one h] with n hn i
    have hm : IsLocalMax (fun x => diagonalCutoff n (Function.update V i x)) (V i) := by
      apply Eventually.of_forall
      intro x
      simp only [Function.update_eq_self,hn]
      exact (diagonalCutoff_range n _).2
    rw [particleGradient,gradient,hm.fderiv_eq_zero,map_zero]
  unfold Function.Injective at h
  push_neg at h
  obtain ⟨a,b,he,hne⟩ := h
  filter_upwards with n i
  have hz := (diagonalCutoff_eventually_zero n hne he).self_of_nhds
  have hm : IsLocalMin (fun x => diagonalCutoff n (Function.update V i x)) (V i) := by
    apply Eventually.of_forall
    intro x
    simp only [Function.update_eq_self,hz]
    exact (diagonalCutoff_range n _).1
  rw [particleGradient,gradient,hm.fderiv_eq_zero,map_zero]

private theorem measurable_field {p : Configuration N → Configuration N} (hp : Continuous p) :
    Measurable (fun V => collisionForm V (p V)) := by
  have hm : Measurable (fun V : Configuration N => (V,p V)) :=
    measurable_id.prodMk hp.measurable
  have h := (measurable_collisionForm (N := N)).comp hm
  simp only [Function.comp_def] at h
  exact h

theorem diagonalCutoff_energy_measurable (n : ℕ) :
    Measurable (fun V : Configuration N =>
      collisionForm V (fun i => particleGradient (diagonalCutoff n) i V)) := by
  have hc : Continuous (fun V : Configuration N =>
      fun i => particleGradient (diagonalCutoff n) i V) :=
    continuous_pi fun i => (contDiff_particleGradient (diagonalCutoff_smooth n) i).continuous
  exact measurable_field hc

theorem diagonalCutoff_energy_integrable (hK : IsCompact K) (n : ℕ) :
    IntegrableOn (fun V => collisionForm V (fun i => particleGradient (diagonalCutoff n) i V)) K := by
  obtain ⟨B,hB,hb⟩ := DiagonalEnergy.majorant hK
  unfold IntegrableOn at hB
  refine hB.mono' (diagonalCutoff_energy_measurable n).aestronglyMeasurable ?_
  filter_upwards with V
  rw [Real.norm_of_nonneg (collisionForm_nonneg _ _)]
  exact hb n V

/-- Compact sets have vanishing integrated energy cost for removing all
collision diagonals, including simultaneous collisions. -/
theorem diagonalCutoff_energy_tendsto (hK : IsCompact K) :
    Tendsto (fun n => ∫ V in K, collisionForm V
      (fun i => particleGradient (diagonalCutoff n) i V)) atTop (𝓝 0) := by
  obtain ⟨B,hB,hb⟩ := DiagonalEnergy.majorant hK
  rw [← integral_zero (μ := volume.restrict K) (G := ℝ)]
  refine tendsto_integral_of_dominated_convergence B
    (fun n => (diagonalCutoff_energy_measurable n).aestronglyMeasurable) hB ?_ ?_
  · intro n
    filter_upwards with V
    rw [Real.norm_of_nonneg (collisionForm_nonneg _ _)]
    exact hb n V
  · filter_upwards with V
    apply tendsto_const_nhds.congr'
    filter_upwards [diagonalCutoff_gradient_eventually_zero V] with n hn
    simp [collisionForm,pairCost,hn]

end FengWangKac
