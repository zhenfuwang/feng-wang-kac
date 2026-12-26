import FengWangKac.SuperadditivityMarginals

/-!
# Centered tests of first marginals

Exchangeability puts every label under the same marginal density.
Centering a test by any fixed reference expectation then taking the
difference cancels the two constants exactly.
-/

noncomputable section
open MeasureTheory Real Finset

namespace FengWangKac.Sharp

variable {N : ℕ} {F P : Configuration N → ℝ} {ρ : Velocity → ℝ}
  {b : Configuration 1 → ℝ}

def centeredTest (ρ : Velocity → ℝ) (b : Configuration 1 → ℝ) (V : Configuration N) :=
  (N:ℝ)⁻¹ * ∑ i, (b (fun _ => V i) - ∫ x : Configuration 1, b x * tensorDensity ρ x)

theorem centeredTest_measurable (hm : Measurable b) (ρ : Velocity → ℝ) :
    Measurable (centeredTest (N := N) ρ b) := by
  unfold centeredTest
  fun_prop

theorem centered_test_one (hn : 1 ≤ N) (hF : EntropyPair F (tensorDensity ρ))
    (he : ExchangeableDensity F) (hg : PositiveDensity ρ)
    (hm : Measurable b) (hb : ∀ x, ‖b x‖ ≤ 1) :
    Integrable (fun V => centeredTest ρ b V * F V) ∧
    (∫ V, centeredTest ρ b V * F V) = (∫ x, b x * marginalDensity hn F x) -
      ∫ x : Configuration 1, b x * tensorDensity ρ x := by
  let c := ∫ x : Configuration 1, b x * tensorDensity ρ x
  let A := fun (i : Fin N) (V : Configuration N) => b (fun _ => V i)
  let X := fun (i : Fin N) (V : Configuration N) => A i V * F V - c * F V
  have hi (i : Fin N) : Integrable (fun V => A i V * F V) :=
    hF.integrable_left.bdd_mul (hm.comp (measurable_pi_lambda _ fun _ =>
      measurable_pi_apply i)).aestronglyMeasurable ⟨1,fun _ => hb _⟩
  have hj (i : Fin N) : Integrable (X i) := (hi i).sub (hF.integrable_left.const_mul c)
  have hl (i : Fin N) : (∫ V, X i V) = (∫ x, b x * marginalDensity hn F x) - c := by
    let j : Fin 1 ↪ Fin N := ⟨fun _ => i,fun _ _ _ => Subsingleton.elim _ _⟩
    have hw : (∫ V, A i V * F V) = ∫ x, b x * marginalDensity hn F x :=
      he.all_marginals hF hg hn j b hm hb
    unfold X
    rw [integral_sub (hi i) (hF.integrable_left.const_mul c),hw,integral_const_mul,hF.mass,mul_one]
  have hx : (fun V => centeredTest ρ b V * F V) =
      fun V => (N:ℝ)⁻¹ * ∑ i, X i V := by
    funext V
    simp only [centeredTest,mul_assoc,sum_mul,sub_mul,X,A,c]
  rw [hx,integral_const_mul,integral_finset_sum _ (fun i _ => hj i)]
  refine ⟨(integrable_finset_sum _ (fun i _ => hj i)).const_mul _,?_⟩
  have hn' : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N from hn)
  simp only [hl,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,inv_mul_cancel_left₀ hn'.ne',c]

theorem centered_test_pair (hn : 1 ≤ N) (hF : EntropyPair F (tensorDensity ρ))
    (hP : EntropyPair P (tensorDensity ρ)) (he : ExchangeableDensity F)
    (he' : ExchangeableDensity P) (hg : PositiveDensity ρ)
    (hm : Measurable b) (hb : ∀ x, ‖b x‖ ≤ 1) :
    (∫ V, centeredTest ρ b V * (F V - P V)) =
      ∫ x, b x * (marginalDensity hn F x - marginalDensity hn P x) := by
  obtain ⟨hi,hw⟩ := centered_test_one hn hF he hg hm hb
  obtain ⟨hj,hw'⟩ := centered_test_one hn hP he' hg hm hb
  simp_rw [mul_sub]
  rw [integral_sub hi hj,hw,hw',integral_sub
    ((hF.marginal hg hn).integrable_left.bdd_mul hm.aestronglyMeasurable ⟨1,hb⟩)
    ((hP.marginal hg hn).integrable_left.bdd_mul hm.aestronglyMeasurable ⟨1,hb⟩)]
  ring

end FengWangKac.Sharp
