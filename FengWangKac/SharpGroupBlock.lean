import FengWangKac.SharpGroupCenter
import FengWangKac.SharpGroupRows
import FengWangKac.SharpGroupDifference

/-!
# A group of centered rows with an envelope at the fixed label
-/

noncomputable section
open MeasureTheory Real Finset
namespace FengWangKac.Sharp.Ghost
open Rosenthal

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β} {m n r : ℕ} {B C : ℝ}

variable [IsProbabilityMeasure μ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] {U : α × α → E} {W d : α → ℝ}

theorem row_moment {y : α} (hn : 0 < n) (hr : 0 < r) (hd : Envelope μ n r d B)
    (hu : StronglyMeasurable U) (hw : 0 ≤ W y) (he : ∀ x, ‖U (x,y)‖^2 ≤ W y * d x) :
    Moment (law μ n) r (fun X => ‖rowSum μ U X y‖^2)
      ((copyCost r * rawCost r * (n*B)) * W y) := by
  let u (x : α) := U (x,y)
  have hm : StronglyMeasurable u := hu.comp_measurable (measurable_id.prodMk measurable_const)
  have hi := hd.integrable hm he
  have h₁ := hd.weight_bound hn hr hm hw he
  have h₂ := difference_moment hr (repeated_value hm n) h₁
  have h₃ := centered_moment (repeated_integrable hi n) h₂
  simp_rw [rowSum_eq hi]
  exact h₃.enlarge (le_of_eq (by ring))

def block (μ : Measure α) (U : α × α → E) (X : Fin n → α) (Y : Fin m → α) :=
  ∑ j, ‖rowSum μ U X (Y j)‖^2

theorem block_moment {D : α × α → ℝ} (hn : 0 < n) (hr : 0 < r)
    (hd : ∀ y, Envelope μ n r (fun x => D (x,y)) B)
    (hu : StronglyMeasurable U) (hw : ∀ y, 0 ≤ W y)
    (he : ∀ x y, ‖U (x,y)‖^2 ≤ W y * D (x,y)) (Y : Fin m → α) :
    Moment (law μ n) r (fun X => block μ U X Y)
      ((copyCost r * rawCost r * (n*B)) * statistic W univ Y) := by
  unfold statistic
  rw [mul_sum]
  exact Moment.sum (f := fun j X => ‖rowSum μ U X (Y j)‖^2)
    (W := fun j => (copyCost r * rawCost r * (n*B)) * W (Y j)) univ hr fun j =>
      row_moment hn hr (hd (Y j)) hu (hw _) (fun x => he x _)

omit [CompleteSpace E] in
theorem block_measurable (hu : StronglyMeasurable U) (n m : ℕ) :
    Measurable (fun z : (Fin n → α) × (Fin m → α) => block μ U z.1 z.2) :=
  Finset.measurable_fun_sum
    (f := fun j (z : (Fin n → α) × (Fin m → α)) => ‖rowSum μ U z.1 (z.2 j)‖^2)
    univ fun j _ => ((rowSum_measurable (μ := μ) hu n).comp_measurable
      (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))).norm.measurable.pow_const 2

end FengWangKac.Sharp.Ghost
