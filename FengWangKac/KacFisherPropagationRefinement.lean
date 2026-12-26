import FengWangKac.KacFisherPropagationMesh

/-!
# Refining the time steps and the collision kernel

The first natural index selects the regularization and the second
selects the time step. Polynomial replacement at accuracy h² costs at
most (T+1)h up to time T. Neither the energy envelope nor the Fisher
estimate loses a factor depending on the kernel regularization.
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ContDiff Topology

namespace FengWangKac.KacFisherPropagation

def scale (n : ℕ) := 1 / ((n:ℝ) + 1)

theorem scale_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity

theorem scale_le (n : ℕ) : scale n ≤ 1 :=
  (div_le_iff₀ (by positivity : 0 < (n:ℝ) + 1)).mpr (by simp)

theorem scale_limit : Tendsto scale atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

theorem scale_right : Tendsto scale atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨scale_limit,Eventually.of_forall scale_pos⟩

variable {N : ℕ} {D : Set (Configuration N)} {F W : Configuration N → ℝ}
  {P : ℕ → ℕ → ℕ → Configuration N → ℝ} {T : ℝ}

def Refinement (D : Set (Configuration N)) (F : Configuration N → ℝ)
    (P : ℕ → ℕ → ℕ → Configuration N → ℝ) :=
  ∀ n m, Iteration D (scale n) (scale m) (scale m ^ 2) F (P n m)

theorem refinement_exists (hN : 0 < N) (hD : IsCompact D) (hf : ContDiff ℝ 1 F)
    (hp : ∀ V, 0 < F V) (he : Symmetric F) : ∃ P, Refinement D F P := by
  choose P hP using fun n m => iteration_exists hN (scale_pos n) (scale_pos m).le
    (pow_pos (scale_pos m) 2) hD hf hp he
  exact ⟨P,hP⟩

theorem replacement_error {m k : ℕ} (ht : (k:ℝ) * scale m ≤ T) :
    ((k:ℝ) + 1) * scale m ^ 2 ≤ (T + 1) * scale m := by
  have he := mul_le_mul_of_nonneg_right (add_le_add ht (scale_le m)) (scale_pos m).le
  linarith only [he]

namespace Refinement

variable [NeZero N]

theorem envelope (p : Refinement D F P) (n m k : ℕ) (ht : (k:ℝ) * scale m ≤ T)
    {E a b : ℝ} (hD : ∀ V, energy V = E → V ∈ D)
    (hb : ∀ V, energy V = E → a ≤ F V ∧ F V ≤ b) :
    ∀ V, energy V = E → a - (T+1) * scale m ≤ P n m k V ∧
      P n m k V ≤ b + (T+1) * scale m := by
  intro V hV
  obtain ⟨hl,hu⟩ := (p n m).shell (scale_pos n) (scale_pos m).le k E a b hD hb V hV
  exact ⟨(sub_le_sub_left (replacement_error ht) _).trans hl,
    hu.trans (add_le_add le_rfl (replacement_error ht))⟩

theorem mass (p : Refinement D F P) (hw : AllWeights W) (hd : Function.support W ⊆ D)
    (hf : Continuous F) (n m k : ℕ) (ht : (k:ℝ) * scale m ≤ T) :
    |average W (P n m k) - average W F| ≤ (T+1) * scale m * (∫ V, W V) := by
  refine ((p n m).mass (scale_pos n) (scale_pos m).le hw hd hf k).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (replacement_error ht) (integral_nonneg hw.2.2.1)

theorem fisher (p : Refinement D F P) (hw : AllWeights W) (hd : Function.support W ⊆ D)
    (hf : ContDiff ℝ 1 F) (hp : ∀ V, 0 < F V) (n m k : ℕ) (ht : (k:ℝ) * scale m ≤ T) :
    average W (totalCost (P n m k)) ≤ average W (totalCost F) +
      (T+1) * scale m * (∫ V, W V) := by
  refine ((p n m).fisher (scale_pos n) (scale_pos m).le hw hd hf hp k).trans (add_le_add le_rfl ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (replacement_error ht) (integral_nonneg hw.2.2.1)

theorem bounded (p : Refinement D F P) (hw : AllWeights W) (hd : Function.support W ⊆ D)
    (hr : ∀ V ∈ D, ∀ U, energy U = energy V → U ∈ D)
    (hD : IsCompact D) (hf : Continuous F) (hT : 0 ≤ T) :
    ∃ A > (0 : ℝ), ∃ B > (0 : ℝ), ∀ n m k : ℕ, (k:ℝ) * scale m ≤ T →
      (∀ V, |W V * P n m k V| ≤ A) ∧ average W (P n m k) ≤ B := by
  obtain ⟨a,ha⟩ := hw.2.1.exists_bound_of_continuous hw.1
  obtain ⟨b,hb⟩ := hD.exists_bound_of_continuousOn hf.continuousOn
  have hμ : 0 ≤ ∫ V, W V := integral_nonneg hw.2.2.1
  refine ⟨(|a|+1) * (|b| + (T+1)),by positivity,|average W F| + (T+1) * (∫ V, W V) + 1,
    by positivity,?_⟩
  intro n m k ht
  have hh := mul_le_of_le_one_right (by positivity : 0 ≤ T+1) (scale_le m)
  constructor
  · intro V
    by_cases hz : W V = 0
    · rw [hz,zero_mul,abs_zero]; positivity
    have hv := hd hz
    have hu (U) (hx : energy U = energy V) : -|b| ≤ F U ∧ F U ≤ |b| :=
      abs_le.mp (by rw [← Real.norm_eq_abs]; exact (hb U (hr V hv U hx)).trans (le_abs_self _))
    have hu' := (p.envelope n m k ht (hr V hv) hu V rfl).2
    rw [abs_mul,abs_of_pos (((p n m).state k).2.1 V)]
    refine mul_le_mul ?_ (hu'.trans (add_le_add le_rfl hh))
      (((p n m).state k).2.1 V).le (by positivity)
    rw [← Real.norm_eq_abs]
    exact ((ha V).trans (le_abs_self _)).trans (le_add_of_nonneg_right zero_le_one)
  · have hm := (abs_le.mp (p.mass hw hd hf n m k ht)).2
    linarith only [hm,mul_le_mul_of_nonneg_right hh hμ,le_abs_self (average W F)]

end Refinement
end FengWangKac.KacFisherPropagation
