import FengWangKac.KacFisherPropagationRefinement

/-!
# Vanishing residuals on each finite time interval

The first limit refines time at fixed regularization. The second
removes the regularization using L¹ convergence of the generator.
The per-unit-time error and the accumulated error vanish uniformly
over all mesh points in the time interval.
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ContDiff Topology

namespace FengWangKac.KacFisherPropagation.Refinement

variable {N : ℕ} [NeZero N] {D : Set (Configuration N)} {F W φ : Configuration N → ℝ}
  {P : ℕ → ℕ → ℕ → Configuration N → ℝ} {T ε : ℝ}

theorem increment (p : Refinement D F P) (hw : AllWeights W) (hd : Function.support W ⊆ D)
    (hr : ∀ V ∈ D, ∀ U, energy U = energy V → U ∈ D)
    (hD : IsCompact D) (hf : Continuous F) (hT : 0 ≤ T)
    (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ m : ℕ in atTop, ∀ k : ℕ, (k:ℝ) * scale m ≤ T →
      |observe φ W (P n m (k+1)) - observe φ W (P n m k) -
        scale m * observe (kacGenerator φ) W (P n m k)| ≤ scale m * ε := by
  obtain ⟨A,_,B,_,hb⟩ := p.bounded hw hd hr hD hf hT
  have hl := ((generatorError_tendsto hφ hk).comp scale_right).const_mul A
  rw [mul_zero] at hl
  filter_upwards [hl.eventually (gt_mem_nhds (half_pos hε))] with n hn
  obtain ⟨C,hC,he⟩ := one_step_error (scale_pos n) hw hφ hk
  let J := ∫ V, |φ V| * W V
  have hl' := scale_limit.mul_const (J + C * B)
  rw [zero_mul] at hl'
  filter_upwards [hl'.eventually (gt_mem_nhds (half_pos hε))] with m hm k ht
  obtain ⟨U,hu,hg⟩ := (p n m).step k
  have hi : |observe φ W (mix U) - observe φ W (P n m k) -
        scale m * observe (kacGenerator φ) W (P n m k)| ≤
        C * scale m ^ 2 * B + scale m * (A * generatorError (scale n) φ) :=
    (he (scale_pos m).le ((p n m).smooth k) (hb n m k ht).1 hu).trans
      (add_le_add (mul_le_mul_of_nonneg_left (hb n m k ht).2 (by positivity)) le_rfl)
  have hj := observe_error hw hd hφ.continuous (mix_smooth hu.smooth).continuous hg
  have ht' : scale m * (J + C * B) + A * generatorError (scale n) φ ≤ ε :=
    (add_le_add hm.le hn.le).trans_eq (add_halves ε)
  have ha : ∀ a b c d : ℝ, |a - b - c| ≤ |a - d| + |d - b - c| := by
    intro a b c d
    rw [show a - b - c = a - d + (d - b - c) by ring]
    exact abs_add_le _ _
  refine (ha _ _ _ (observe φ W (mix U))).trans ((add_le_add hj hi).trans ?_)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left ht' (scale_pos m).le)
  unfold J
  ring

theorem residual (p : Refinement D F P) (hw : AllWeights W) (hd : Function.support W ⊆ D)
    (hr : ∀ V ∈ D, ∀ U, energy U = energy V → U ∈ D)
    (hD : IsCompact D) (hf : Continuous F) (hT : 0 ≤ T)
    (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ m : ℕ in atTop, ∀ k : ℕ, (k:ℝ) * scale m ≤ T →
      |observe φ W (P n m k) - observe φ W F -
        scale m * ∑ j ∈ Finset.range k, observe (kacGenerator φ) W (P n m j)| ≤ ε := by
  let δ := ε / (T+1)
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [p.increment hw hd hr hD hf hT hφ hk hδ] with n hn
  have hl := (scale_limit.pow 2).mul_const (∫ V, |φ V| * W V)
  rw [zero_pow (by decide : 2 ≠ 0),zero_mul] at hl
  filter_upwards [hn,hl.eventually (gt_mem_nhds hδ)] with m hm hi k ht
  let e (k : ℕ) := observe φ W (P n m k) - observe φ W F -
      scale m * ∑ j ∈ Finset.range k, observe (kacGenerator φ) W (P n m j)
  have he (k : ℕ) (hk : (k:ℝ) * scale m ≤ T) :
      |e k| ≤ δ + k * scale m * δ := by
    induction k with
    | zero =>
      have hz := (observe_error hw hd hφ.continuous hf (p n m).initial).trans hi.le
      simpa [e] using hz
    | succ k ih =>
      have hk' : (k:ℝ) * scale m ≤ T :=
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr k.le_succ) (scale_pos m).le).trans hk
      have hs : e (k+1) = e k + (observe φ W (P n m (k+1)) - observe φ W (P n m k) -
          scale m * observe (kacGenerator φ) W (P n m k)) := by
        unfold e
        rw [Finset.sum_range_succ]
        ring
      rw [hs]
      refine (abs_add_le _ _).trans ((add_le_add (ih hk') (hm k hk')).trans_eq ?_)
      push_cast
      ring
  refine (he _ ht).trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_right ht hδ.le)).trans_eq ?_)
  rw [← one_add_mul,add_comm,show δ = ε / (T+1) from rfl,mul_div_cancel₀ _ (by positivity)]

end FengWangKac.KacFisherPropagation.Refinement
