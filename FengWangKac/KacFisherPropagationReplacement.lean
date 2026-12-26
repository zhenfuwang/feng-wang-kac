import FengWangKac.KacFisherPropagationApproximation

/-!
# Replacing a smooth step by a polynomial

At a strictly positive smooth density the Fisher integrand depends
continuously on the value and first derivative. On a compact set we
can therefore enforce arbitrarily small errors for both the density
and the total particle Fisher integrand with a single polynomial.
-/

noncomputable section
open MeasureTheory Real Metric Set Filter InnerProductSpace
open scoped ContDiff Topology

namespace FengWangKac.KacFisherPropagation

variable {N : ℕ} {F : Configuration N → ℝ} {D : Set (Configuration N)}

private abbrev Jet (N : ℕ) := ℝ × (Configuration N →L[ℝ] ℝ)

private def evaluateCost (x : Jet N) :=
  ∑ i : Fin N, ‖(toDual ℝ Velocity).symm ((x.1⁻¹ • x.2).comp (injectionAt i))‖^2 * x.1

set_option maxHeartbeats 800000 in
private theorem evaluateCost_continuous {x : Jet N} (hx : 0 < x.1) :
    ContinuousAt evaluateCost x := by
  let f := fun z : Jet N => ∑ i : Fin N,
    ‖(toDual ℝ Velocity).symm (z.2.comp (injectionAt i))‖^2 * z.1
  have hf : Continuous f := continuous_finset_sum _ fun _ _ =>
    (((toDual ℝ Velocity).symm.continuous.comp
      (continuous_snd.clm_comp continuous_const)).norm.pow _).mul continuous_fst
  have hg : ContinuousAt (fun z : Jet N => (z.1,z.1⁻¹ • z.2)) x :=
    continuousAt_fst.prodMk ((continuousAt_fst.inv₀ hx.ne').smul continuousAt_snd)
  change ContinuousAt (f ∘ (fun z : Jet N => (z.1,z.1⁻¹ • z.2))) x
  exact hf.continuousAt.comp hg

private theorem totalCost_eval (hf : ContDiff ℝ 1 F) (hp : ∀ V, 0 < F V) (V : Configuration N) :
    totalCost F V = evaluateCost (F V,fderiv ℝ F V) := by
  have ht : fderiv ℝ (log ∘ F) V = (F V)⁻¹ • fderiv ℝ F V :=
    fderiv.log (hf.differentiable le_rfl V) (hp V).ne'
  simp only [totalCost,cost,projectGradient,ht,evaluateCost]

theorem Approximation.cost_limit (hD : IsCompact D) (hf : ContDiff ℝ 1 F)
    (hp : ∀ V, 0 < F V) {P : ℕ → Configuration N → ℝ} (h : Approximation D F P)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ V ∈ D, |totalCost (P n) V - totalCost F V| ≤ ε := by
  let A := fun V => (F V,fderiv ℝ F V)
  have hc : IsCompact (A '' D) := hD.image (hf.continuous.prodMk (hf.continuous_fderiv le_rfl))
  have ha (x) (hx : x ∈ A '' D) : ContinuousAt evaluateCost x := by
    obtain ⟨V,_,rfl⟩ := hx
    exact evaluateCost_continuous (hp V)
  obtain ⟨δ,hδ,hd⟩ := mem_uniformity_dist.mp
    (hc.uniformContinuousAt_of_continuousAt evaluateCost ha (dist_mem_uniformity hε))
  filter_upwards [h.value _ (half_pos hδ),h.derivative _ (half_pos hδ)] with n hv hj V hV
  let y := (P n V,fderiv ℝ (P n) V)
  have hy : dist (A V) y < δ := by
    rw [dist_comm,Prod.dist_eq]
    exact max_lt ((Real.dist_eq _ _).trans_le (hv V hV) |>.trans_lt (half_lt_self hδ))
      ((dist_eq_norm _ _).trans_le (hj V hV) |>.trans_lt (half_lt_self hδ))
  have hl : dist (evaluateCost (A V)) (evaluateCost y) < ε := hd hy ⟨V,hV,rfl⟩
  rw [totalCost_eval ((configuration_smooth (h.polynomial n)).of_le (by simp)) (h.positive n),
    totalCost_eval hf hp,← Real.dist_eq,dist_comm]
  exact hl.le

theorem polynomial_replacement (hD : IsCompact D) (hf : ContDiff ℝ 1 F)
    (hp : ∀ V, 0 < F V) (he : Symmetric F) {ε : ℝ} (hε : 0 < ε) :
    ∃ P ∈ configurationAlgebra N, (∀ V, 0 < P V) ∧ Symmetric P ∧
      ∀ V ∈ D, |P V - F V| ≤ ε ∧ |totalCost P V - totalCost F V| ≤ ε := by
  obtain ⟨P,h⟩ := symmetric_approximation hD hf (fun V => (hp V).le) he
  obtain ⟨n,hv,hc⟩ := ((h.value ε hε).and (h.cost_limit hD hf hp hε)).exists
  exact ⟨P n,h.polynomial n,h.positive n,h.symmetric n,fun V hV => ⟨hv V hV,hc V hV⟩⟩

end FengWangKac.KacFisherPropagation
