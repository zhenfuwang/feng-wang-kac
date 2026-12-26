import FengWangKac.SharpTailFisherCost

/-!
# Fisher propagation for general symmetric data

The proof uses the polynomial approximation and compact energy
multipliers of the particle equation. The particle Fisher bound is
the square root of the initial average Fisher cost.
-/

noncomputable section
open MeasureTheory Real Filter Set
open scoped ContDiff Topology

namespace FengWangKac.Sharp
open KacFisherPropagation

variable {N : ℕ} [NeZero N] {F W : Configuration N → ℝ}
  {P : Level → ℕ → Configuration N → ℝ} {G : ℝ → Configuration N → ℝ}

private theorem coordinate (p : Orbit F P) (hc : ContDiff ℝ 1 F) (hp : ∀ V, 0 < F V)
    (hi : Integrable (totalCost F)) (hw : AllWeights W) (he : KacFisherPropagation.Symmetric W)
    (hu : ∀ V, W V ≤ 1) (i : Fin N) {t : ℝ} (ht : 0 ≤ t) :
    ∀ᶠ j in stages, average W (cost (injectionAt i) (P j (frameIndex j t))) ≤
      (∫ V, totalCost F V) / N + ((t+1) * stepSize j * (∫ V, W V)) / N := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hd : ∀ᶠ j : Level in stages, Function.support W ⊆ lowEnergy j.1 N :=
    all_stages ((exhaust hw.2.1.isCompact).mono fun _ h => Eventually.of_forall fun _ =>
      Eventually.of_forall fun _ => (subset_tsupport W).trans h)
  have hv : average W (totalCost F) ≤ ∫ V, totalCost F V := by
    have h := totalCost_continuous_one hc hp
    refine integral_mono ((hw.1.mul h).integrable_of_hasCompactSupport hw.2.1.mul_right)
      hi fun V => mul_le_of_le_one_left ?_ (hu V)
    exact Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (hp V).le
  filter_upwards [hd] with j hj
  have h := (p j.1).fisher hw hj hc hp j.2.1 j.2.2 _ (frameIndex_le j ht)
  apply (mul_le_mul_iff_right₀ hn).mp
  rw [← cost_split (p.smooth _ _) (p.positive _ _) (p.symmetric _ _) hw he,
    ← add_div,mul_div_cancel₀ _ hn.ne']
  exact h.trans (add_le_add hv le_rfl)

private theorem quadratic {I D B : ℝ} (hI : 0 ≤ I) (h : ∀ b : ℝ, 2*b*D ≤ I + b^2 * B) :
    |D| ≤ √I * √B := by
  have hd : discrim B (-2*D) I ≤ 0 :=
    discrim_le_zero fun x => by linarith only [h x]
  rw [discrim] at hd
  rw [← sqrt_sq_eq_abs,← sqrt_mul hI]
  exact sqrt_le_sqrt (by linarith only [hd])

theorem endpoint_fisher (e : Endpoint P G) (p : Orbit F P)
    (hc : ContDiff ℝ 1 F) (hp : ∀ V, 0 < F V)
    (hi : Integrable (totalCost F)) (t : ℝ) (ht : 0 ≤ t) :
    ParticleFisherBound (G t) (√((∫ V, totalCost F V) / N)) := by
  intro i X hx hk
  obtain ⟨W,hw,he,hu,ho⟩ := weight_on_compact hk.isCompact
  have hI : 0 ≤ (∫ V, totalCost F V) / N := div_nonneg
    (integral_nonneg fun V => Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (hp V).le)
    (Nat.cast_nonneg _)
  apply quadratic hI
  intro b
  have hdiv := e t ht _ (continuous_particleDivergence hx i) (compact_div_one hk i)
  have hsq := e t ht _ (hx.continuous.norm.pow 2) (compact_sq_norm hk)
  have herr := (((size_limit.const_mul (t+1)).mul_const (∫ V, W V)).div_const N).const_add
    ((∫ V, totalCost F V) / N)
  rw [mul_zero,zero_mul,zero_div,add_zero] at herr
  refine le_of_tendsto_of_tendsto (hdiv.const_mul (2*b)) (herr.add (hsq.const_mul (b^2))) ?_
  filter_upwards [coordinate p hc hp hi hw he hu i ht] with j hj
  exact (fisher_test (p.smooth j (frameIndex j t)) (p.positive j _) hw hx hk ho i b).trans
    (add_le_add hj le_rfl)

end FengWangKac.Sharp
