import FengWangKac.SharpSquareTilt
import FengWangKac.RenyiGaussian

/-! # The global second likelihood moment, including infinite values -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ContDiff Topology InnerProductSpace

namespace FengWangKac.Sharp.Square

variable {n : ℕ} {P : ℝ → Configuration n → ℝ} {F : Configuration n → ℝ}
  {u : ℝ → Velocity → ℝ} {f g : Velocity → ℝ} {x e : Velocity} {t l L : ℝ}
open scoped ENNReal

def secondMoment (F : Configuration n → ℝ) (g : Velocity → ℝ) : ℝ≥0∞ :=
  ∫⁻ V, ENNReal.ofReal (F V ^ 2 / tensorDensity g V)

theorem mgf_pos (hg : ∀ v, 0 < g v) (hj : Integrable (tilt x g)) : 0 < mgf g x := by
  have h (v) : 0 < tilt x g v := mul_pos (exp_pos _) (hg v)
  apply (integral_pos_iff_support_of_nonneg (fun v => (h v).le) hj).mpr
  have he : Function.support (tilt x g) = univ :=
    Set.eq_univ_of_forall fun v => (h v).ne'
  rw [he]
  exact isOpen_univ.measure_pos volume univ_nonempty

theorem exponential_bound (hp : IsWeakKacSolution P) (h₀ : P 0 =ᵐ[volume] tensorDensity f)
    (ht : 0 ≤ t) (hi : Integrable (tilt x f)) (hg : PositiveDensity g)
    (hj : Integrable (tilt ((2:ℝ) • x) g)) :
    ENNReal.ofReal ((mgf f x ^ 2 / mgf g ((2:ℝ) • x)) ^ n) ≤ secondMoment (P t) g := by
  let Q := fun V => P t V ^ 2 / tensorDensity g V
  have hm : AEStronglyMeasurable Q volume :=
    (((hp.integrable ht).aemeasurable.pow_const 2).div
      (tensorDensity_integrable hg.integrable).aemeasurable).aestronglyMeasurable
  have hq : 0 ≤ᵐ[volume] Q := ae_of_all _ fun V =>
    div_nonneg (sq_nonneg _) (tensorDensity_pos hg.pos V).le
  by_cases hiq : Integrable Q
  · unfold secondMoment
    rw [← ofReal_integral_eq_lintegral_ofReal hiq hq,div_pow]
    exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ (pow_pos (mgf_pos hg.pos hj) n)).mpr
      (cauchy hp h₀ ht hi hg.pos hj hiq))
  have hn : secondMoment (P t) g = ⊤ :=
    not_ne_iff.mp (mt (lintegral_ofReal_ne_top_iff_integrable hm hq).mp hiq)
  rw [hn]
  exact le_top

end FengWangKac.Sharp.Square
