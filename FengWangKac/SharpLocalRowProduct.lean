import FengWangKac.SharpLocalCount
import Mathlib.Algebra.BigOperators.Fin

/-!
# Tensors of a conditional density with a common first coordinate

The tensor has unit mass after integrating out all but the chosen label.
Consequently restricting that label to U costs exactly the reference mass
of U, independently of the number of remaining labels.
-/

noncomputable section
open MeasureTheory Real Finset
namespace FengWangKac.Sharp
open Rosenthal

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
  {m : ℕ} {U : Set α} {K : α × α → ℝ}

def rowProduct (K : α × α → ℝ) (i : Fin m) (X : Fin m → α) :=
  ∏ j ∈ univ.erase i, K (X i,X j)

private theorem row_integral (hK : Measurable K) (hn : ∀ z, 0 ≤ K z)
    (hm : ∀ᵐ x ∂μ, (∫ y, K (x,y) ∂μ) = 1) (n : ℕ) :
    let G := fun z : α × (Fin n → α) => ∏ j, K (z.1,z.2 j)
    Integrable G (μ.prod (law μ n)) ∧ ∀ᵐ x ∂μ, (∫ Y, G (x,Y) ∂law μ n) = 1 := by
  intro G
  have hg : Measurable G := Finset.measurable_prod _ fun j _ =>
    hK.comp (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))
  have he : ∀ᵐ x ∂μ, (∫ Y, G (x,Y) ∂law μ n) = 1 := by
    filter_upwards [hm] with x hx
    exact (integral_fintype_prod_eq_pow (ι := Fin n) (μ := μ) (fun y => K (x,y))).trans
      (by rw [hx,one_pow])
  refine ⟨(integrable_prod_iff hg.aestronglyMeasurable).mpr ⟨?_,?_⟩,he⟩
  · filter_upwards [he] with x hx
    exact Integrable.of_integral_ne_zero (hx.trans_ne one_ne_zero)
  · refine (integrable_const (1:ℝ)).congr ?_
    filter_upwards [he] with x hx
    refine hx.symm.trans (integral_congr_ae ?_)
    filter_upwards with Y
    exact (Real.norm_of_nonneg (prod_nonneg fun _ _ => hn _)).symm

theorem integral_rowProduct (hK : Measurable K) (hn : ∀ z, 0 ≤ K z)
    (hm : ∀ᵐ x ∂μ, (∫ y, K (x,y) ∂μ) = 1) (hu : MeasurableSet U) (i : Fin m) :
    let g := fun X : Fin m → α => U.indicator (fun _ => (1:ℝ)) (X i) * rowProduct K i X
    Integrable g (law μ m) ∧ (∫ X, g X ∂law μ m) = μ.real U := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ n =>
    intro g
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => α) i
    have he : MeasurePreserving e (law μ (n+1)) (μ.prod (law μ n)) :=
      measurePreserving_piFinSuccAbove (fun _ => μ) i
    let G := fun z : α × (Fin n → α) => ∏ j, K (z.1,z.2 j)
    let f := fun z : α × (Fin n → α) => U.indicator (fun _ => (1:ℝ)) z.1 * G z
    have hf : g = f ∘ e := by
      funext X
      change _ * rowProduct K i X = _ * ∏ j, K (X i,X (i.succAbove j))
      congr 1
      rw [rowProduct,Fin.univ_succAbove n i,erase_cons,prod_map]
      rfl
    obtain ⟨hg,hi⟩ := row_integral hK hn hm n
    have hf' : Integrable f (μ.prod (law μ n)) := by
      refine hg.bdd_mul ((measurable_const.indicator hu).comp measurable_fst).aestronglyMeasurable
        ⟨1,fun z => ?_⟩
      by_cases hz : z.1 ∈ U <;> simp [hz]
    rw [hf]
    refine ⟨(he.integrable_comp_emb e.measurableEmbedding).mpr hf',?_⟩
    refine (he.integral_comp' f).trans ((integral_prod f hf').trans ?_)
    have h : (∫ x, U.indicator (fun _ => (1:ℝ)) x ∂μ) = μ.real U := by
      rw [integral_indicator hu]
      simp
    refine Eq.trans (integral_congr_ae ?_) h
    filter_upwards [hi] with x hx
    dsimp only [f]
    rw [integral_const_mul,show (∫ y, G (x,y) ∂law μ n) = 1 from hx,mul_one]

end FengWangKac.Sharp
