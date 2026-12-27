import FengWangKac.BoltzmannSignCharacter

/-! # Comparison of exponential moments by absolute coefficient domination -/

noncomputable section
open MeasureTheory Real Finset Filter
open scoped InnerProductSpace Topology ENNReal

namespace FengWangKac.Boltzmann.Sums
open Sharp.Rosenthal Sharp.Ghost

variable {n N : ℕ} {A B C D a b c d s t r p q : ℝ}

variable {f g h : Mask n → ℝ}

def Dominates (g f : Mask n → ℝ) :=
  ∀ χ, Character χ → |avg (fun x => χ x * exp (f x))| ≤ avg (fun x => χ x * exp (g x))

theorem dominates_zero (n : ℕ) :
    Dominates (fun _ : Mask n => 0) (fun _ => 0) := by
  intro χ hχ
  simp [abs_of_nonneg hχ.avg_nonneg]

theorem expand_factor (χ f : Mask n → ℝ) (hh : Character h) (a : ℝ) :
    avg (fun x => χ x * exp (a*h x + f x)) =
    cosh a * avg (fun x => χ x * exp (f x)) +
      sinh a * avg (fun x => χ x * h x * exp (f x)) := by
  rw [← avg_mul,← avg_mul,← avg_add]
  congr 1
  ext x
  rw [exp_add,hh.factor]
  ring

theorem Dominates.step (hgf : Dominates g f) (hh : Character h) (hb : |a| ≤ b) :
    Dominates (fun x => b*h x + g x) (fun x => a*h x + f x) := by
  intro χ hχ
  rw [expand_factor χ f hh,expand_factor χ g hh]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos (cosh_pos a),abs_sinh]
  have hc := hgf χ hχ
  have hs := hgf _ (hχ.mul hh)
  exact add_le_add
    (mul_le_mul (cosh_le_cosh.mpr (hb.trans (le_abs_self _))) hc (abs_nonneg _) (cosh_pos _).le)
    (mul_le_mul (sinh_le_sinh.mpr hb) hs (abs_nonneg _)
      (sinh_nonneg_iff.mpr ((abs_nonneg _).trans hb)))

theorem sign_domination {ι : Type*} (I : Finset ι) (u v : ι → ℝ)
    (χ : ι → Mask n → ℝ) (hχ : ∀ i, Character (χ i)) (hv : ∀ i, |u i| ≤ v i) :
    avg (fun x => exp (∑ i ∈ I, u i * χ i x)) ≤
      avg (fun x => exp (∑ i ∈ I, v i * χ i x)) := by
  classical
  have hd : Dominates (fun x => ∑ i ∈ I, v i * χ i x) (fun x => ∑ i ∈ I, u i * χ i x) := by
    induction I using Finset.induction_on with
    | empty => simpa using dominates_zero n
    | @insert i I hi ih =>
      simp only [sum_insert hi]
      exact ih.step (hχ i) (hv i)
  have he := hd _ (char_one n)
  simp only [one_mul] at he
  exact (le_abs_self _).trans he

end FengWangKac.Boltzmann.Sums
