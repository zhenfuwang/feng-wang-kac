import FengWangKac.SharpLocalTests
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# An everywhere symmetric version of the two-label density

Swapping the ordered labels gives equality of integrals on all measurable
sets. Symmetrization can therefore be performed without changing entropy.
-/

noncomputable section
open MeasureTheory Real
namespace FengWangKac.Sharp
open Rosenthal

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
  {m : ℕ} {a : α → ℝ} {b : α × α → ℝ} {r : (Fin m → α) → ℝ}

theorem LabelTests.swap (h : LabelTests μ r a b) (hm : 2 ≤ m) :
    b =ᵐ[μ.prod μ] b ∘ Prod.swap := by
  let i : Fin m := ⟨0,by omega⟩
  let j : Fin m := ⟨1,by omega⟩
  have hij : i ≠ j := fun e => Nat.zero_ne_one (congrArg Fin.val e)
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ h.int_b h.int_b.swap ?_
  intro U hu _
  let g := U.indicator (1 : α × α → ℝ)
  have hg : Test g := by
    refine ⟨measurable_one.indicator hu,1,fun z => ?_⟩
    by_cases hz : z ∈ U <;> simp [g,hz]
  have he : (∫ z, b z * g z ∂μ.prod μ) = ∫ z, b z * g z.swap ∂μ.prod μ :=
    (h.two i j hij g hg).symm.trans (h.two j i hij.symm _ (hg.comp measurable_swap))
  have ha (f : α × α → ℝ) :
      (∫ z in U, f z ∂μ.prod μ) = ∫ z, f z * g z ∂μ.prod μ := by
    rw [← integral_indicator hu]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    by_cases hz : z ∈ U <;> simp [g,hz]
  rw [ha,ha,he,← integral_prod_swap (fun z => b z * g z.swap)]
  simp only [Prod.swap_swap,Function.comp_apply]

theorem LabelTests.symmetric_version (h : LabelTests μ r a b) (hm : 2 ≤ m)
    (hb : Measurable b) (hn : ∀ z, 0 ≤ b z) :
    ∃ c : α × α → ℝ, LabelTests μ r a c ∧ Measurable c ∧
      (∀ z, 0 ≤ c z) ∧ (∀ x y, c (x,y) = c (y,x)) ∧ b =ᵐ[μ.prod μ] c := by
  let c := fun z => (b z + b z.swap) / 2
  have hc : b =ᵐ[μ.prod μ] c := by
    filter_upwards [h.swap hm] with z hz
    change b z = b z.swap at hz
    unfold c
    linarith only [hz]
  refine ⟨c,⟨h.mass,h.int_a,h.int_b.congr hc,h.one,?_⟩,
    (hb.add (hb.comp measurable_swap)).div_const _,fun z => div_nonneg (add_nonneg (hn _) (hn _)) zero_le_two,
    fun x y => ?_,hc⟩
  · intro i j hij g hg
    refine (h.two i j hij g hg).trans (integral_congr_ae ?_)
    exact hc.mono fun z hz => congrArg (· * g z) hz
  · simp only [c,Prod.swap_prod_mk,add_comm]

end FengWangKac.Sharp
