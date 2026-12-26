import FengWangKac.SharpLabelsCoordinates
import FengWangKac.SharpLabelsSymmetry

/-!
# One- and two-label tests for a particle density

Use product likelihoods on the reference measure and their measurable
nonnegative representatives. The symmetric second density and the
first density have the original total marginal entropies.
-/

noncomputable section
open MeasureTheory Real
namespace FengWangKac.Sharp
open Rosenthal

variable {m : ℕ} {F : Configuration m → ℝ} {f : Velocity → ℝ}

private def two_labels (i j : Fin m) (h : i ≠ j) : Fin 2 ↪ Fin m where
  toFun := ![i,j]
  inj' := by
    intro x y
    fin_cases x <;> fin_cases y <;> simp [h,h.symm]

theorem label_tests (h : ExchangeableDensity F) (hF : EntropyPair F (tensorDensity f))
    (hf : PositiveDensity f) (hm : 2 ≤ m) :
    let μ := (hf.law : Measure Velocity)
    ∃ (a : Velocity → ℝ) (b : Velocity × Velocity → ℝ),
      LabelTests μ (labelRatio F f) a b ∧ Measurable a ∧ Measurable b ∧
      (∀ x, 0 ≤ a x) ∧ (∀ z, 0 ≤ b z) ∧ (∀ x y, b (x,y) = b (y,x)) ∧
      Integrable (fun x => a x * log (a x)) μ ∧
      Integrable (fun z => b z * log (b z)) (μ.prod μ) ∧
      (∫ x, a x * log (a x) ∂μ) = blockD F f 1 ∧
      (∫ z, b z * log (b z) ∂μ.prod μ) = blockD F f 2 := by
  intro μ
  obtain ⟨a,ma,na,ia,ha,ta,ea,h₁⟩ := ratio_coordinates h hF hf
    (show 1 ≤ m by omega) (MeasurableEquiv.funUnique (Fin 1) Velocity)
    (measurePreserving_funUnique μ _)
  obtain ⟨b,mb,nb,ib,_,tb,eb,h₂⟩ := ratio_coordinates h hF hf hm
    MeasurableEquiv.finTwoArrow (measurePreserving_finTwoArrow μ)
  have hx : LabelTests μ (labelRatio F f) a b := by
    refine ⟨ha,ia,ib,?_,?_⟩
    · intro i g hg
      exact h₁ ⟨fun _ => i,fun _ _ _ => Subsingleton.elim _ _⟩ g hg
    · intro i j hij g hg
      exact h₂ (two_labels i j hij) g hg
  obtain ⟨c,hc,mc,nc,sc,he⟩ := hx.symmetric_version hm mb nb
  have he' : (fun z => b z * log (b z)) =ᵐ[μ.prod μ] fun z => c z * log (c z) :=
    he.mono fun _ hz => congrArg (fun x => x * log x) hz
  exact ⟨a,c,hc,ma,mc,na,nc,sc,ta,tb.congr he',ea,(integral_congr_ae he'.symm).trans eb⟩

end FengWangKac.Sharp
