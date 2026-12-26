import FengWangKac.KacFisherPropagationRefinementLimit
import FengWangKac.InitialParticleFisher
import FengWangKac.KacRadialSandwich

/-!
# Polynomial orbits from the product datum

For initial data in Assumption 1.2 the unnormalized total Fisher cost
is N times the one-particle information. On each energy ball the
refined orbits inherit the two Gaussian bounds with an additive error
at most (T+1)h. Smooth energy cutoffs bounded by one see at most the
initial total cost, up to the same error integrated against the cutoff.
-/

noncomputable section
open MeasureTheory Real Finset Filter
open scoped ContDiff Topology

namespace FengWangKac.KacFisherPropagation

variable {N : ℕ} {a : InitialBounds} {f : Velocity → ℝ} {K : ℝ}
  {P : ℕ → ℕ → ℕ → Configuration N → ℝ}

theorem tensor_one (hf : InitialDensity a f) :
    ContDiff ℝ 1 (tensorDensity (N := N) f) :=
  contDiff_prod (t := univ) (f := fun (j : Fin N) (V : Configuration N) => f (V j))
    fun j _ => hf.contDiff_one.comp (contDiff_apply ℝ Velocity j)

theorem tensor_cost (hf : InitialDensity a f) :
    Integrable (totalCost (tensorDensity (N := N) f)) ∧
      (∫ V, totalCost (tensorDensity (N := N) f) V) = N * a.I₀ := by
  have hl : ContDiff ℝ 1 (logTensor (N := N) f) :=
    (tensor_one hf).log (fun V => (tensorDensity_pos hf.pos V).ne')
  have he (i : Fin N) (V : Configuration N) :
      cost (injectionAt i) (tensorDensity f) V =
      ‖productScore f V i‖ ^ 2 * tensorDensity f V := by
    have hg : projectGradient (injectionAt i) (log ∘ tensorDensity f) V = productScore f V i := by
      rw [show productScore f V i = _ from (particleGradient_logTensor hf.pos V i).symm,
        particleGradient_eq (hl.differentiable le_rfl V)]
      rfl
    rw [cost,hg]
  unfold totalCost
  simp_rw [he]
  have hi (i : Fin N) (_ : i ∈ univ) := (hf.productScore_fisher i).1
  refine ⟨integrable_finset_sum _ hi,?_⟩
  rw [integral_finset_sum _ hi]
  simp [(hf.productScore_fisher _).2]

theorem product_refinement (hN : 0 < N) (hf : InitialDensity a f) (K : ℝ) :
    ∃ P, Refinement (lowEnergy K N) (tensorDensity f) P :=
  refinement_exists hN (lowEnergy_isCompact K N) (tensor_one hf) (tensorDensity_pos hf.pos)
    (fun σ V => tensorDensity_permute f V σ)

namespace Refinement

variable [NeZero N]

theorem product_fisher (p : Refinement (lowEnergy K N) (tensorDensity f) P)
    (hf : InitialDensity a f) {W : Configuration N → ℝ} (hw : AllWeights W)
    (hd : Function.support W ⊆ lowEnergy K N) (hu : ∀ V, W V ≤ 1)
    {T : ℝ} (n m k : ℕ) (ht : (k:ℝ) * scale m ≤ T) :
    average W (totalCost (P n m k)) ≤ N * a.I₀ + (T+1) * scale m * (∫ V, W V) := by
  refine (p.fisher hw hd (tensor_one hf) (tensorDensity_pos hf.pos) n m k ht).trans
    (add_le_add ?_ le_rfl)
  obtain ⟨hi,he⟩ := tensor_cost (N := N) hf
  rw [← he]
  have hc := totalCost_continuous_one (tensor_one (N := N) hf) (tensorDensity_pos hf.pos)
  refine integral_mono ((hw.1.mul hc).integrable_of_hasCompactSupport hw.2.1.mul_right) hi
    fun V => mul_le_of_le_one_left ?_ (hu V)
  exact sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (tensorDensity_pos hf.pos V).le

theorem product_envelope (p : Refinement (lowEnergy K N) (tensorDensity f) P)
    (hf : InitialDensity a f) :
    ∃ C > (0 : ℝ), ∃ c > (0 : ℝ), ∃ D > (0 : ℝ), ∃ d > (0 : ℝ),
      ∀ {T : ℝ} (n m k : ℕ), (k:ℝ) * scale m ≤ T → ∀ V ∈ lowEnergy K N,
        d * exp (-D * energy V) - (T+1) * scale m ≤ P n m k V ∧
        P n m k V ≤ C * exp (-c * energy V) + (T+1) * scale m := by
  obtain ⟨C,hC,c,hc,D,hD,d,hd,_,hb,_⟩ := hf.integrable_radial_sandwich N
  refine ⟨C,hC,c,hc,D,hD,d,hd,?_⟩
  intro T n m k ht V hV
  refine p.envelope n m k ht (E := energy V) ?_ ?_ V rfl
  · intro U hU
    exact (show energy U ≤ K * N by rw [hU]; exact hV)
  · intro U hU
    rw [← hU]
    exact hb U

theorem product_residual (p : Refinement (lowEnergy K N) (tensorDensity f) P)
    (hf : InitialDensity a f) {W φ : Configuration N → ℝ} (hw : AllWeights W)
    (hd : Function.support W ⊆ lowEnergy K N) {T ε : ℝ} (hT : 0 ≤ T)
    (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ m : ℕ in atTop, ∀ k : ℕ, (k:ℝ) * scale m ≤ T →
      |observe φ W (P n m k) - observe φ W (tensorDensity f) -
        scale m * ∑ j ∈ range k, observe (kacGenerator φ) W (P n m j)| ≤ ε := by
  refine p.residual hw hd ?_ (lowEnergy_isCompact K N) (tensor_one hf).continuous hT hφ hk hε
  intro V hV U hU
  exact (show energy U ≤ K * N by rw [hU]; exact hV)

end Refinement
end FengWangKac.KacFisherPropagation
