import FengWangKac.KacFisherPropagationExchange

/-!
# A symmetric one-step approximation to the full particle equation

Sampling an ordered pair with replacement gives probability 2/N² to
each unordered collision. The physical time in a pair resolvent is
therefore N/2 times the requested step size. The resulting weak
equation uses the corresponding pair output in each summand.
-/

noncomputable section
open MeasureTheory Real Finset
open scoped ContDiff

namespace FengWangKac.KacFisherPropagation

variable {N : ℕ} {s h : ℝ} {F W φ : Configuration N → ℝ}
  {U : Choices N → Configuration N → ℝ}

def AllWeights (W : Configuration N → ℝ) :=
  Continuous W ∧ HasCompactSupport W ∧ (∀ V, 0 ≤ W V) ∧
    ∀ i j, i ≠ j → InvariantWeight i j W

theorem all_energy_weights {ψ : ℝ → ℝ} (hs : ContDiff ℝ ∞ ψ)
    (hk : HasCompactSupport ψ) (hp : ∀ y, 0 ≤ y → 0 ≤ ψ y) :
    AllWeights (ψ ∘ energy (N := N)) :=
  ⟨(hs.comp contDiff_energy).continuous,hasCompactSupport_comp_energy hk,
    fun V => hp _ ((Nat.cast_nonneg N).trans (energy_ge_count V)),
    fun _ _ hij => energy_weight hij hs hk hp⟩

namespace OutputFamily

theorem individual_mass (hu : OutputFamily s h F U) (hs : 0 < s) (hh : 0 ≤ h)
    (hf : ContDiff ℝ ∞ F) (hw : AllWeights W) (a : Choices N) :
    average W (U a) = average W F := by
  obtain ⟨i,j⟩ := a
  by_cases hij : i = j
  · subst j
    rw [hu.diagonal hs hh hf]
  exact (hu.step (i,j)).mass hij hs (hw.2.2.2 _ _ hij) hf (hu.smooth (i,j))

theorem individual_cost (hu : OutputFamily s h F U) (hs : 0 < s) (hh : 0 ≤ h)
    (hf : ContDiff ℝ ∞ F) (hp : ∀ V, 0 < F V) (he : Symmetric F)
    (hw : AllWeights W) (a : Choices N) :
    average W (totalCost (U a)) ≤ average W (totalCost F) := by
  obtain ⟨i,j⟩ := a
  by_cases hij : i = j
  · subst j
    rw [hu.diagonal hs hh hf]
  exact (hu.step (i,j)).total_contraction hij hs hh (hw.2.2.2 _ _ hij) hf hp
    (hu.smooth (i,j)) (hu.pos (i,j)) (he _)

theorem individual_test (hu : OutputFamily s h F U) (hs : 0 < s) (hh : 0 ≤ h)
    (hf : ContDiff ℝ ∞ F) (hw : AllWeights W) (hφ : ContDiff ℝ ∞ φ) (a : Choices N) :
    average W (fun V => φ V * U a V) = average W (fun V => φ V * F V) +
      h * average W (fun V => pairOperator a.1 a.2 s φ V * U a V) := by
  obtain ⟨i,j⟩ := a
  by_cases hij : i = j
  · subst j
    simp [hu.diagonal hs hh hf,pairOperator_self,average]
  exact (hu.step (i,j)).test hij hs (hw.2.2.2 _ _ hij) hf (hu.smooth (i,j)) hφ

theorem mass [NeZero N] (hu : OutputFamily s h F U) (hs : 0 < s) (hh : 0 ≤ h)
    (hf : ContDiff ℝ ∞ F) (hw : AllWeights W) :
    average W (mix U) = average W F := by
  rw [average_mix hw.1 hw.2.1 (fun a => (hu.smooth a).continuous)]
  simp only [hu.individual_mass hs hh hf hw,sum_const,card_univ,nsmul_eq_mul]
  exact inv_mul_cancel_left₀ (by positivity) _

theorem contraction [NeZero N] (hu : OutputFamily s h F U) (hs : 0 < s) (hh : 0 ≤ h)
    (hf : ContDiff ℝ ∞ F) (hp : ∀ V, 0 < F V) (he : Symmetric F) (hw : AllWeights W) :
    average W (totalCost (mix U)) ≤ average W (totalCost F) :=
  average_cost_mix hw.1 hw.2.1 hw.2.2.1 hu.smooth hu.pos (hu.individual_cost hs hh hf hp he hw)

theorem test [NeZero N] (hu : OutputFamily s (N * h / 2) F U) (hs : 0 < s) (hh : 0 ≤ h)
    (hf : ContDiff ℝ ∞ F) (hw : AllWeights W) (hφ : ContDiff ℝ ∞ φ) :
    average W (fun V => φ V * mix U V) = average W (fun V => φ V * F V) +
      h * ((∑ a, average W (fun V => pairOperator a.1 a.2 s φ V * U a V)) / (2 * N)) := by
  have hem : (fun V => φ V * mix U V) = mix (fun a V => φ V * U a V) := by
    funext V
    rw [mix,mix,← mul_sum,mul_left_comm]
  rw [hem,average_mix hw.1 hw.2.1 (fun a => hφ.continuous.mul (hu.smooth a).continuous)]
  simp only [hu.individual_test hs (by positivity) hf hw hφ,sum_add_distrib,← mul_sum,
    sum_const,card_univ,nsmul_eq_mul,Choices,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  field_simp

end OutputFamily

theorem symmetric_step (hN : 0 < N) (hs : 0 < s) (hh : 0 ≤ h)
    (hf : F ∈ configurationAlgebra N) (hp : ∀ V, 0 < F V) (he : Symmetric F) :
    ∃ U : Choices N → Configuration N → ℝ, OutputFamily s (N * h / 2) F U ∧
      ContDiff ℝ ∞ (mix U) ∧ (∀ V, 0 < mix U V) ∧ Symmetric (mix U) ∧
      (∀ (V : Configuration N) (a b : ℝ), (∀ W, energy W = energy V → a ≤ F W ∧ F W ≤ b) →
        a ≤ mix U V ∧ mix U V ≤ b) ∧
      ∀ W, AllWeights W → average W (mix U) = average W F ∧
        average W (totalCost (mix U)) ≤ average W (totalCost F) ∧
        ∀ φ, ContDiff ℝ ∞ φ → average W (fun V => φ V * mix U V) =
          average W (fun V => φ V * F V) +
          h * ((∑ a, average W (fun V => pairOperator a.1 a.2 s φ V * U a V)) / (2 * N)) := by
  letI : NeZero N := ⟨hN.ne'⟩
  have hh' : 0 ≤ N * h / 2 := by positivity
  obtain ⟨U,hu⟩ := exists_outputs hs hh' hf hp he
  have hd := configuration_smooth hf
  refine ⟨U,hu,mix_smooth hu.smooth,mix_pos hu.pos,hu.symmetric hs hh' he,?_,?_⟩
  · intro V a b hb
    exact mix_bounds fun k => hu.shell_bounds hs hh' hd k V hb
  · intro W hw
    exact ⟨hu.mass hs hh' hd hw,hu.contraction hs hh' hd hp he hw,
      fun _ hφ => hu.test hs hh hd hw hφ⟩

end FengWangKac.KacFisherPropagation
