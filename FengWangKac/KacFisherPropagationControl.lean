import FengWangKac.KacFisherPropagationIteration

/-!
# Uniform mass and Fisher control along the mesh

The only losses come from polynomial replacement. Each such loss
costs at most the chosen accuracy times the integral of the weight.
No smoothness beyond C¹ of the initial density is needed.
-/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff

namespace FengWangKac.KacFisherPropagation

variable {N : ℕ} {D : Set (Configuration N)} {s h ε : ℝ} {F G W : Configuration N → ℝ}
  {P : ℕ → Configuration N → ℝ}

theorem totalCost_continuous_one (hf : ContDiff ℝ 1 F) (hp : ∀ V, 0 < F V) :
    Continuous (totalCost F) := by
  have hl : ContDiff ℝ 1 (log ∘ F) := hf.log fun V => (hp V).ne'
  refine continuous_finset_sum _ fun k _ => ?_
  have hc : Continuous (projectGradient (injectionAt k) (log ∘ F)) :=
    (InnerProductSpace.toDual ℝ Velocity).symm.continuous.comp
      ((hl.continuous_fderiv le_rfl).clm_comp continuous_const)
  exact (hc.norm.pow 2).mul hf.continuous

theorem average_difference (hw : Continuous W) (hk : HasCompactSupport W)
    (hp : ∀ V, 0 ≤ W V) (hd : Function.support W ⊆ D)
    (hf : Continuous F) (hg : Continuous G) (hb : ∀ V ∈ D, |G V - F V| ≤ ε) :
    |average W G - average W F| ≤ ε * (∫ V, W V) := by
  unfold average
  rw [← integral_sub ((hw.mul hg).integrable_of_hasCompactSupport hk.mul_right)
    ((hw.mul hf).integrable_of_hasCompactSupport hk.mul_right),← integral_const_mul,← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((hw.integrable_of_hasCompactSupport hk).const_mul ε)
    (ae_of_all _ fun V => ?_)
  by_cases hz : W V = 0
  · simp [hz]
  rw [← mul_sub,Real.norm_eq_abs,abs_mul,abs_of_nonneg (hp V),mul_comm ε]
  exact mul_le_mul_of_nonneg_left (hb V (hd hz)) (hp V)

namespace Iteration

variable [NeZero N]

theorem mass (it : Iteration D s h ε F P) (hs : 0 < s) (hh : 0 ≤ h)
    (hw : AllWeights W) (hd : Function.support W ⊆ D) (hf : Continuous F) (m : ℕ) :
    |average W (P m) - average W F| ≤ ((m:ℝ)+1) * (ε * ∫ V, W V) := by
  induction m with
  | zero =>
    simpa using average_difference hw.1 hw.2.1 hw.2.2.1 hd hf
      (it.smooth 0).continuous it.initial.density
  | succ m ih =>
    obtain ⟨U,hu,hg⟩ := it.step m
    have he := average_difference hw.1 hw.2.1 hw.2.2.1 hd
      (mix_smooth hu.smooth).continuous (it.smooth (m+1)).continuous hg.density
    rw [hu.mass hs (by positivity) (it.smooth m) hw] at he
    refine (abs_sub_le _ (average W (P m)) _).trans ((add_le_add he ih).trans_eq ?_)
    push_cast
    ring

theorem fisher (it : Iteration D s h ε F P) (hs : 0 < s) (hh : 0 ≤ h)
    (hw : AllWeights W) (hd : Function.support W ⊆ D) (hf : ContDiff ℝ 1 F) (hp : ∀ V, 0 < F V)
    (m : ℕ) :
    average W (totalCost (P m)) ≤ average W (totalCost F) + ((m:ℝ)+1) * (ε * ∫ V, W V) := by
  induction m with
  | zero =>
    have he := (abs_le.mp (average_difference hw.1 hw.2.1 hw.2.2.1 hd
      (totalCost_continuous_one hf hp)
      (totalCost_continuous (it.smooth 0) (it.state 0).2.1) it.initial.fisher)).2
    push_cast
    linarith only [he]
  | succ m ih =>
    obtain ⟨U,hu,hg⟩ := it.step m
    have he := (abs_le.mp (average_difference hw.1 hw.2.1 hw.2.2.1 hd
      (totalCost_continuous (mix_smooth hu.smooth) (mix_pos hu.pos))
      (totalCost_continuous (it.smooth (m+1)) (it.state (m+1)).2.1) hg.fisher)).2
    have hl := hu.contraction hs (by positivity) (it.smooth m) (it.state m).2.1 (it.state m).2.2 hw
    push_cast
    linarith only [he,hl,ih]

end Iteration
end FengWangKac.KacFisherPropagation
