import FengWangKac.BoltzmannPairVariance
import FengWangKac.BoltzmannLocalizedLinear

/-! # Mean square of the sum of the kernel rows -/

noncomputable section
open MeasureTheory Real Finset Filter
open scoped InnerProductSpace Topology ENNReal

namespace FengWangKac.Boltzmann.Sums
open Sharp.Rosenthal Sharp.Ghost

variable {n N : ℕ} {A B C D a b c d s t r p q : ℝ}
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
variable {G : Set (Fin n → α)} {H : α × α → ℝ} {g : α → ℝ}

def rowSquare (μ : Measure α) (H : α × α → ℝ) (x : α) :=
  ∫ y, H (x,y)^2 ∂μ

def rowSum (H : α × α → ℝ) (X : Fin n → α) (y : α) :=
  ∑ i, H (X i,y)

/-- Keep the squared norm of the entire sum. Individual row bounds alone do
not give a uniform conditional variance bound on the good set. -/
def rowEnergy (μ : Measure α) (H : α × α → ℝ) (X : Fin n → α) :=
  ∫ y, rowSum H X y ^ 2 ∂μ

omit [IsProbabilityMeasure μ] in
theorem rowEnergy_nonneg (μ : Measure α) (H : α × α → ℝ) (X : Fin n → α) :
    0 ≤ rowEnergy μ H X := integral_nonneg fun _ => sq_nonneg _

omit [IsProbabilityMeasure μ] in
theorem Centered.rowSum_meas (hc : Centered μ H) :
    Measurable (fun z : (Fin n → α) × α => rowSum H z.1 z.2) := by
  have hm := hc.measurable
  unfold rowSum
  fun_prop

theorem Centered.rowEnergy_meas (hc : Centered μ H) :
    Measurable (rowEnergy (n := n) μ H) :=
  (hc.rowSum_meas.pow_const 2).stronglyMeasurable.integral_prod_right'.measurable

theorem Centered.row_variance (hc : Centered μ H) (hi : MemLp H 2 (μ.prod μ))
    (ha : (∫ z, H z ^ 2 ∂μ.prod μ) ≤ A) (n : ℕ) :
    Integrable (rowEnergy (n := n) μ H) (law μ n) ∧
    (∫ X, rowEnergy μ H X ∂law μ n) ≤ n * A := by
  have hL : MemLp (fun z : (Fin n → α) × α => rowSum H z.1 z.2) 2
      ((law μ n).prod μ) := by
    unfold rowSum
    exact memLp_finset_sum univ (f := fun (i : Fin n) (z : (Fin n → α) × α) => H (z.1 i,z.2)) fun i _ =>
      hi.comp_measurePreserving ((eval_law μ i).prod (MeasurePreserving.id μ))
  have he : (fun y => ∫ X, rowSum H X y ^ 2 ∂law μ n) =ᵐ[μ]
      fun y => n * ∫ x, H (x,y) ^ 2 ∂μ := by
    filter_upwards [hi.integrable_sq.prod_left_ae,hc.row] with y hy hz
    have h₂ := (memLp_two_iff_integrable_sq
      (hc.measurable.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable).mpr hy
    have h₀ : (∫ x, H (x,y) ∂μ) = 0 := by simp_rw [fun x => hc.symmetry x y]; exact hz
    have hv := (linear_variance (univ : Finset (Fin n)) (fun _ x => H (x,y))
      (fun _ _ => h₂) (fun _ _ => h₀)).2
    simpa [rowSum] using hv
  refine ⟨hL.integrable_sq.integral_prod_left,?_⟩
  unfold rowEnergy
  rw [integral_integral_swap hL.integrable_sq,integral_congr_ae he,integral_const_mul,
    ← integral_prod_symm _ hi.integrable_sq]
  exact mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg _)

end FengWangKac.Boltzmann.Sums
