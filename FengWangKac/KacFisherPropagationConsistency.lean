import FengWangKac.KacFisherPropagationAverage

/-!
# Weak consistency of the averaged implicit step

A second application of the one-pair weak equation eliminates the
separate pair outputs from the first-order term. The remainder is
uniform in the input and in the step size at fixed regularization.
-/

noncomputable section
open MeasureTheory Real Finset
open scoped ContDiff

namespace FengWangKac.KacFisherPropagation

variable {N : ℕ} {s h : ℝ} {F W φ : Configuration N → ℝ}
  {U : Choices N → Configuration N → ℝ}

def averageRate (W : Configuration N → ℝ) (s : ℝ) (φ F : Configuration N → ℝ) :=
  (∑ a : Choices N, average W (fun V => pairOperator a.1 a.2 s φ V * F V)) / (2 * N)

def secondAction (s : ℝ) (φ : Configuration N → ℝ) (a : Choices N) :=
  pairOperator a.1 a.2 s (pairOperator a.1 a.2 s φ)

theorem OutputFamily.expansion [NeZero N] (hu : OutputFamily s (N * h / 2) F U)
    (hs : 0 < s) (hh : 0 ≤ h) (hf : ContDiff ℝ ∞ F) (hw : AllWeights W)
    (hφ : ContDiff ℝ ∞ φ) :
    average W (fun V => φ V * mix U V) - average W (fun V => φ V * F V) -
      h * averageRate W s φ F =
      h^2 / 4 * ∑ a, average W (fun V => secondAction s φ a V * U a V) := by
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have ha (a : Choices N) :
      average W (fun V => pairOperator a.1 a.2 s φ V * U a V) =
      average W (fun V => pairOperator a.1 a.2 s φ V * F V) +
      N * h / 2 * average W (fun V => secondAction s φ a V * U a V) :=
    hu.individual_test hs (by positivity) hf hw (pairOperator_smooth hs hφ _ _) a
  rw [hu.test hs hh hf hw hφ,averageRate]
  simp only [ha,sum_add_distrib,← mul_sum]
  field_simp
  ring

theorem AllWeights.test_bound (hw : AllWeights W) (hφ : Continuous φ) :
    ∃ C > (0:ℝ), ∀ G : Configuration N → ℝ, Continuous G → (∀ V, 0 ≤ G V) →
      |average W (fun V => φ V * G V)| ≤ C * average W G := by
  obtain ⟨C,hC⟩ := hw.2.1.isCompact.exists_bound_of_continuousOn hφ.continuousOn
  refine ⟨|C| + 1,by positivity,?_⟩
  intro G hg hp
  have hi := (hw.1.mul hg).integrable_of_hasCompactSupport (μ := volume) hw.2.1.mul_right
  unfold average
  rw [← Real.norm_eq_abs,← integral_const_mul]
  refine norm_integral_le_of_norm_le (hi.const_mul _) (ae_of_all _ fun V => ?_)
  by_cases h : W V = 0
  · simp [h]
  have hb : |φ V| ≤ |C| + 1 := by
    rw [← Real.norm_eq_abs]
    exact (hC V (subset_tsupport W (Function.mem_support.mpr h))).trans
      ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one))
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (hw.2.2.1 V),abs_of_nonneg (hp V),
    mul_left_comm]
  exact mul_le_mul_of_nonneg_right hb (mul_nonneg (hw.2.2.1 V) (hp V))

theorem local_consistency [NeZero N] (hs : 0 < s) (hw : AllWeights W)
    (hφ : ContDiff ℝ ∞ φ) :
    ∃ C > (0:ℝ), ∀ {h : ℝ} {F : Configuration N → ℝ} {U : Choices N → Configuration N → ℝ},
      0 ≤ h → ContDiff ℝ ∞ F → OutputFamily s (N * h / 2) F U →
      |average W (fun V => φ V * mix U V) - average W (fun V => φ V * F V) -
        h * averageRate W s φ F| ≤ C * h^2 * average W F := by
  have hc (a : Choices N) : Continuous (secondAction s φ a) :=
    (pairOperator_smooth hs (pairOperator_smooth hs hφ _ _) _ _).continuous
  choose C hC hbound using fun a => hw.test_bound (hc a)
  refine ⟨(∑ a, C a) / 4,div_pos (sum_pos (fun a _ => hC a) univ_nonempty) (by norm_num),?_⟩
  intro h F U hh hf hu
  rw [hu.expansion hs hh hf hw hφ,abs_mul,abs_of_nonneg (by positivity : 0 ≤ h^2 / 4)]
  have hb (a : Choices N) : |average W (fun V => secondAction s φ a V * U a V)| ≤
      C a * average W F := by
    rw [← hu.individual_mass hs (by positivity) hf hw a]
    exact hbound a _ (hu.smooth a).continuous fun V => (hu.pos a V).le
  refine (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun a _ => hb a)) (by positivity : 0 ≤ h^2 / 4)).trans_eq ?_
  rw [← sum_mul]
  ring

end FengWangKac.KacFisherPropagation
