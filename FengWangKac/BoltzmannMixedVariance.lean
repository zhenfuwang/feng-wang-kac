import FengWangKac.BoltzmannRowSwap

/-! # Conditional variance of the mixed term with the random row energy retained -/

noncomputable section
open MeasureTheory Real Finset Filter
open scoped InnerProductSpace Topology ENNReal

namespace FengWangKac.Boltzmann.Sums
open Sharp.Rosenthal Sharp.Ghost

variable {n N : ℕ} {A B C D a b c d s t r p q : ℝ}
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
variable {G : Set (Fin n → α)} {H : α × α → ℝ} {g : α → ℝ}

def mixedRow (H : α × α → ℝ) (X : Fin n → α) (j : Fin n) (y : α) :=
  rowSum H X y - H (X j,y)

def mixed (H : α × α → ℝ) (X Y : Fin n → α) := ∑ j, mixedRow H X j (Y j)

theorem Centered.sample_rows (hc : Centered μ H) (hi : MemLp H 2 (μ.prod μ)) (n : ℕ) :
    ∀ᵐ x ∂law μ n, HasRows μ H x ∧ ∀ i, (∫ y, H (x i,y) ∂μ) = 0 := by
  have ha : ∀ᵐ z ∂μ, MemLp (fun y => H (z,y)) 2 μ ∧ (∫ y, H (z,y) ∂μ) = 0 := by
    filter_upwards [hi.integrable_sq.prod_right_ae,hc.row] with z hz he
    exact ⟨(memLp_two_iff_integrable_sq
      (hc.measurable.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mpr hz,he⟩
  have hh := ae_all_iff.mpr (fun i : Fin n => (eval_law μ i).quasiMeasurePreserving.ae ha)
  exact hh.mono fun _ h => ⟨fun i => (h i).1,fun i => (h i).2⟩

theorem mixed_variance {x : Fin n → α} (hx : HasRows μ H x)
    (hz : ∀ i, (∫ y, H (x i,y) ∂μ) = 0) (hb : ∑ i, rowSquare μ H (x i) ≤ B) :
    Integrable (fun Y => mixed H x Y ^ 2) (law μ n) ∧
    (∫ Y, mixed H x Y ^ 2 ∂law μ n) ≤ 2*(n*rowEnergy μ H x + B) := by
  have hi (i) : Integrable (fun y => H (x i,y)) μ := (hx i).integrable (by norm_num)
  have hm (j) : MemLp (mixedRow H x j) 2 μ := hx.sum.sub (hx j)
  have he (j) : (∫ y, mixedRow H x j y ∂μ) = 0 := by
    unfold mixedRow
    rw [integral_sub (hx.sum.integrable (by norm_num)) (hi j),hz j,sub_zero]
    unfold rowSum
    rw [integral_finset_sum _ (fun i _ => hi i)]
    exact sum_eq_zero (fun i _ => hz i)
  obtain ⟨hu,hv⟩ := linear_variance univ (mixedRow H x) (fun j _ => hm j) (fun j _ => he j)
  refine ⟨hu,hv.le.trans ((sum_le_sum (fun j _ => square_sub hx.sum (hx j))).trans ?_)⟩
  rw [← mul_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hb) (by norm_num)

end FengWangKac.Boltzmann.Sums
