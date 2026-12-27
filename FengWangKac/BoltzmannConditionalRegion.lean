import FengWangKac.BoltzmannQuadraticGibbs

/-! # Integration over a fixed subcollection of independent coordinates -/

noncomputable section
open MeasureTheory Real Finset Filter
open scoped InnerProductSpace Topology ENNReal

namespace FengWangKac.Boltzmann.Sums
open Sharp.Rosenthal Sharp.Ghost

variable {n N : ℕ} {A B C D a b c d s t r p q : ℝ}
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
variable {G : Set (Fin n → α)} {H : α × α → ℝ} {g : α → ℝ}
variable {ν : Measure (Fin n → α)} [IsProbabilityMeasure ν]
variable {U V W : (Fin n → α) → ℝ} {I : Finset (Fin n)}
variable {T R L K : ℝ}
open InformationTheory

theorem conditional_expected (I : Finset (Fin n)) (hm : Measurable U)
    (hp : ∀ x, 0 ≤ U x) (hh : ∀ x, Expected (law μ n) (fun y => U (mix I x y)) C) :
    Expected (law μ n) U C := by
  let F := fun z : Copies n α => U (mix I z.1 z.2)
  have he := mix_law (μ := μ) I
  have hF : Measurable F := hm.comp he.measurable
  have h (x : Fin n → α) : (∫ y, ‖F (x,y)‖ ∂law μ n) ≤ C := by
    simp only [F,Real.norm_of_nonneg (hp _)]
    exact (hh x).le
  have hi : Integrable F (doubleLaw μ n) := by
    refine (integrable_prod_iff hF.aestronglyMeasurable).mpr
      ⟨ae_of_all _ (fun x => (hh x).integrable),?_⟩
    refine (integrable_const C).mono'
      hF.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
    exact ae_of_all _ fun x =>
      (Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))).le.trans (h x)
  have hu := (he.integrable_comp hm.aestronglyMeasurable).mp hi
  refine ⟨hu,?_⟩
  rw [integral_mix I hu]
  exact (integral_mono hi.integral_prod_left (integrable_const C) (fun x => (hh x).le)).trans_eq
    (by simp)

def linearSquare (n : ℕ) (s : ℝ) := (n:ℝ)⁻¹ * s^2
def rowScore (I : Finset (Fin n)) (l : (Fin n → α) → α → ℝ) (x : Fin n → α) :=
  linearSquare n (∑ i ∈ I, l x (x i))
def linearCost (A D : ℝ) := (D + (1+linearConstant)) / linearScale (envelopeCap A)

variable {l : (Fin n → α) → α → ℝ}

omit [MeasurableSpace α] in
theorem rowScore_nonneg (I : Finset (Fin n)) (l : (Fin n → α) → α → ℝ) (x : Fin n → α) :
    0 ≤ rowScore I l x := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (sq_nonneg _)

theorem rowScore_meas (I : Finset (Fin n))
    (hm : Measurable (fun z : (Fin n → α) × α => l z.1 z.2)) : Measurable (rowScore I l) := by
  have hu (i : Fin n) : Measurable (fun x => l x (x i)) :=
    hm.comp (measurable_id.prodMk (measurable_pi_apply i))
  unfold rowScore linearSquare
  fun_prop

end FengWangKac.Boltzmann.Sums
