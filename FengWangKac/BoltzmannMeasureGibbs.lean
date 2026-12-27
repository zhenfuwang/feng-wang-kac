import FengWangKac.BoltzmannGibbs
import FengWangKac.BoltzmannExpected
import Mathlib.InformationTheory.KullbackLeibler.Basic

/-! # The Gibbs inequality for probability measures of finite relative entropy -/

noncomputable section
open MeasureTheory Real Finset Filter
open scoped InnerProductSpace Topology ENNReal

namespace FengWangKac.Boltzmann.Sums
open Sharp.Rosenthal Sharp.Ghost

variable {n N : ℕ} {A B C D a b c d s t r p q : ℝ}
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
variable {G : Set (Fin n → α)} {H : α × α → ℝ} {g : α → ℝ}
open InformationTheory
variable {ν : Measure α} [IsProbabilityMeasure ν] {P : α → ℝ} {S : Set α}

theorem entropic_rn (h : klDiv ν μ ≠ ∞) :
    Entropic μ (fun x => (ν.rnDeriv μ x).toReal) (fun _ => 1) := by
  obtain ⟨ha,hi⟩ := klDiv_ne_top_iff.mp h
  refine ⟨ae_of_all _ fun _ => ENNReal.toReal_nonneg,ae_of_all _ fun _ => zero_le_one,
    ae_of_all _ fun _ _ => zero_lt_one,?_,by simp,?_⟩
  · simpa using integral_rnDeriv_smul (f := fun _ => (1:ℝ)) ha
  simpa using (integrable_rnDeriv_mul_log_iff ha).mpr hi

theorem measure_gibbs (h : klDiv ν μ ≠ ∞) (hs : 0 < s)
    (hm : Measurable P) (hp : ∀ x, 0 ≤ P x)
    (he : Expected μ (fun x => exp (s * P x)) C) :
    Expected ν P (((klDiv ν μ).toReal + C) / s) := by
  have ha := (klDiv_ne_top_iff.mp h).1
  have hi : Integrable (expWeight (fun _ => 1) P s) μ := by
    unfold expWeight
    simpa only [one_mul] using he.integrable
  have hz := (entropic_rn h).partition_pos hi
  obtain ⟨hu,hv⟩ := (entropic_rn h).nonnegative_test hs hi hm.aemeasurable (ae_of_all _ hp)
  have hh := (log_le_sub_one_of_pos hz).trans (sub_le_self _ zero_le_one)
  simp only [expWeight,one_mul] at hh hv
  simp only [div_one,integral_rnDeriv_mul_log ha] at hv
  rw [toReal_klDiv_of_measure_eq ha (by simp)]
  simp only [← smul_eq_mul,integrable_rnDeriv_smul_iff ha] at hu
  refine ⟨hu,?_⟩
  rw [← integral_rnDeriv_smul (f := P) ha]
  exact hv.trans (div_le_div_of_nonneg_right (add_le_add le_rfl (hh.trans he.le)) hs.le)

theorem localized_gibbs (h : klDiv ν μ ≠ ∞) (hs : 0 < s) (hS : MeasurableSet S)
    (hm : Measurable P) (hp : ∀ x, 0 ≤ P x)
    (he : Expected μ (S.indicator (fun x => exp (s * P x))) C) :
    Expected ν (S.indicator P) (((klDiv ν μ).toReal + (1+C)) / s) := by
  refine measure_gibbs h hs (hm.indicator hS) (Set.indicator_nonneg (fun x _ => hp x))
    (((Expected.const μ 1).add he).mono (measurable_const.mul (hm.indicator hS)).exp
      (fun _ => (exp_pos _).le) fun x => ?_)
  by_cases hx : x ∈ S
  · simp only [Set.indicator_of_mem hx]
    exact le_add_of_nonneg_left zero_le_one
  simp [hx]

end FengWangKac.Boltzmann.Sums
