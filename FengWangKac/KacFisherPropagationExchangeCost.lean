import FengWangKac.KacFisherPropagationOrbit
import FengWangKac.MollifiedScore

/-!
# Dividing the total Fisher cost among particles

Permutation invariance of the polynomial and its weight makes all
coordinate costs equal. This step recovers the precise initial
one-particle information before taking the limit.
-/

noncomputable section
open MeasureTheory Real Filter Set Finset
open scoped ContDiff Topology

namespace FengWangKac.KacFisherPropagation

variable {N : ℕ} {F W : Configuration N → ℝ} {P : Level → ℕ → Configuration N → ℝ}

theorem cost_invariant (hf : ContDiff ℝ ∞ F) (hp : ∀ V, 0 < F V) (hs : Symmetric F)
    (he : Symmetric W) (i j : Fin N) :
    average W (cost (injectionAt i) F) = average W (cost (injectionAt j) F) := by
  let σ := Equiv.swap i j
  have hl : (log ∘ F) ∘ relabel σ = log ∘ F :=
    funext fun V => congrArg log (hs σ V)
  have ha (V) : particleGradient (log ∘ F) i (relabel σ V) =
      particleGradient (log ∘ F) j V := by
    rw [← particleGradient_relabel,hl,show σ i = j from Equiv.swap_apply_left _ _]
  have ho := (relabel_measurePreserving σ).integral_comp (relabel σ).measurableEmbedding
    (fun V => W V * cost (injectionAt i) F V)
  unfold average
  rw [← ho]
  refine integral_congr_ae (ae_of_all _ fun V => ?_)
  dsimp only [Function.comp_apply]
  rw [cost_particle hf hp,cost_particle hf hp,ha,relabel_apply,hs σ V,he σ V]

theorem cost_split (hf : ContDiff ℝ ∞ F) (hp : ∀ V, 0 < F V) (hs : Symmetric F)
    (hw : AllWeights W) (he : Symmetric W) (i : Fin N) :
    average W (totalCost F) = N * average W (cost (injectionAt i) F) := by
  have hi (j : Fin N) : Integrable (fun V => W V * cost (injectionAt j) F V) :=
    (hw.1.mul (cost_continuous _ hf hp)).integrable_of_hasCompactSupport hw.2.1.mul_right
  have ht : average W (totalCost F) = ∑ j, average W (cost (injectionAt j) F) := by
    simp only [average,totalCost,mul_sum]
    exact integral_finset_sum _ fun j _ => hi j
  rw [ht]
  refine Eq.trans (sum_congr rfl fun j _ => cost_invariant hf hp hs he j i) ?_
  simp

theorem Orbit.coordinate_bound [NeZero N] {a : InitialBounds} {f : Velocity → ℝ}
    (p : Orbit (tensorDensity f) P) (hf : InitialDensity a f)
    (hw : AllWeights W) (he : Symmetric W) (hu : ∀ V, W V ≤ 1)
    (i : Fin N) {t : ℝ} (ht : 0 ≤ t) :
    ∀ᶠ j in stages, average W (cost (injectionAt i) (P j (frameIndex j t))) ≤
      a.I₀ + ((t+1) * stepSize j * (∫ V, W V)) / N := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hd : ∀ᶠ j : Level in stages, Function.support W ⊆ lowEnergy j.1 N :=
    all_stages ((exhaust hw.2.1.isCompact).mono fun _ h => Eventually.of_forall fun _ =>
      Eventually.of_forall fun _ => (subset_tsupport W).trans h)
  filter_upwards [hd] with j hj
  have h := (p j.1).product_fisher hf hw hj hu j.2.1 j.2.2 _ (frameIndex_le j ht)
  apply (mul_le_mul_iff_right₀ hn).mp
  rw [← cost_split (p.smooth _ _) (p.positive _ _) (p.symmetric _ _) hw he,
    mul_add,mul_div_cancel₀ _ hn.ne']
  exact h

theorem compact_div_one {X : Configuration N → Velocity} (hk : HasCompactSupport X) (i : Fin N) :
    HasCompactSupport (particleDivergence X i) :=
  HasCompactSupport.of_support_subset_isCompact hk.isCompact fun _ h =>
    by_contra fun h' => h (particleDivergence_zero_outside h' i)

end FengWangKac.KacFisherPropagation
