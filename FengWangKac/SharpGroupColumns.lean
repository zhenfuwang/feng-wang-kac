import FengWangKac.SharpGroupBlock
import FengWangKac.SharpGhostCenter

/-!
# Bundling a group of columns as a Hilbert-valued test
-/

noncomputable section
open MeasureTheory Real Finset
namespace FengWangKac.Sharp.Ghost
open Rosenthal

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β} {m n r : ℕ} {B C : ℝ}

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {U : α × α → E} {W : α → ℝ} {L : β → ℝ}

abbrev Bundle (E : Type*) (m : ℕ) := PiLp 2 (fun _ : Fin m => E)

def columns (U : α × α → E) (L : β → ℝ) (n m : ℕ)
    (z : (Fin m → α) × β) (_ : Fin n) (x : α) : Bundle E m :=
  WithLp.toLp 2 (fun j => L z.2 • U (x,z.1 j))

theorem columns_measurable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (hu : Measurable U) (hl : Measurable L) (n m : ℕ) :
    StronglyMeasurable (fun z : (Fin n → α) × ((Fin m → α) × β) =>
      value (columns U L n m z.2) z.1) := by
  refine Finset.stronglyMeasurable_fun_sum
    (f := fun i (z : (Fin n → α) × ((Fin m → α) × β)) =>
      columns U L n m z.2 i (z.1 i)) univ ?_
  intro i _
  have hm : Measurable (fun z : (Fin n → α) × ((Fin m → α) × β) =>
      fun j : Fin m => L z.2.2 • U (z.1 i,z.2.1 j)) :=
    measurable_pi_lambda _ fun j => (hl.comp measurable_snd.snd).smul (hu.comp
      (((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply j).comp measurable_snd.fst)))
  exact (PiLp.continuous_toLp 2 (fun _ : Fin m => E)).comp_stronglyMeasurable hm.stronglyMeasurable

omit [MeasurableSpace α] [MeasurableSpace β] in
theorem columns_norm (U : α × α → E) (L : β → ℝ) (i : Fin n)
    (z : (Fin m → α) × β) (x : α) :
    ‖columns U L n m z i x‖^2 = (∑ j, ‖U (x,z.1 j)‖^2) * L z.2 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2,sum_mul]
  exact sum_congr rfl fun j _ => by
    change ‖L z.2 • U (x,z.1 j)‖^2 = _
    rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,mul_comm]

theorem columns_sample [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {D : α × α → ℝ}
    (hm : 0 < m) (hr : 0 < r) (hd : ∀ x, Envelope μ m r (fun y => D (x,y)) B)
    (hu : StronglyMeasurable U) (hw : ∀ x, 0 ≤ W x)
    (he : ∀ x y, ‖U (x,y)‖^2 ≤ W x * D (x,y))
    (hl : Moment ν r (fun t => L t ^ 2) C) (X : Fin n → α) :
    Sample ((law μ m).prod ν) (columns U L n m)
      (fun _ x => (C * rawCost r * (m*B)) * W x) r X := by
  intro i
  have hs := (hd (X i)).weight_bound hm hr
    (hu.comp_measurable (measurable_const.prodMk measurable_id)) (hw (X i)) (he (X i))
  refine ((hs.prod hl).enlarge (C := (C * rawCost r * (m*B)) * W (X i))
    (le_of_eq (by ring))).congr ?_
  exact ae_of_all _ fun z => (columns_norm U L i z (X i)).symm

end FengWangKac.Sharp.Ghost
