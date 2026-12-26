import FengWangKac.SharpGeometrySingle
import FengWangKac.SharpRosenthalProduct

/-!
# Fixed-direction inverse moments of the empirical matrix

The arithmetic-geometric mean bounds the negative power of an average
by a product of much smaller powers. Linearizing each power before
tensorizing gives a bound independent of the number of labels.
-/

noncomputable section
open MeasureTheory Real Finset
namespace FengWangKac.Sharp.Geometry
open Rosenthal

variable {N : ℕ} {s l L : ℝ}

private theorem product_bound {x : Fin N → ℝ} (hx : ∀ i, 0 < x i) (hs : 0 < s)
    (hN : 8 * s ≤ N) :
    0 < (∑ i, x i) / N ∧
    ((∑ i, x i) / N) ^ (-s) ≤ ∏ i, (1 + 8*s/N * x i ^ (-(1:ℝ)/8)) := by
  have hn := (show 0 < 8*s from by positivity).trans_le hN
  have hm := geom_mean_le_arith_mean univ (fun _ => (1:ℝ)) x (fun _ _ => zero_le_one)
    (by simpa using hn) (fun i _ => (hx i).le)
  simp only [Real.rpow_one,one_mul,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hm
  have h₀ : 0 < ∏ i, x i := prod_pos fun i _ => hx i
  have hp : 0 < (∏ i, x i) ^ (N:ℝ)⁻¹ := by positivity
  refine ⟨hp.trans_le hm,(rpow_le_rpow_of_nonpos hp hm (neg_nonpos.mpr hs.le)).trans ?_⟩
  rw [← rpow_mul h₀.le,← finset_prod_rpow _ _ (fun i _ => (hx i).le)]
  refine prod_le_prod (fun i _ => rpow_nonneg (hx i).le _) fun i _ => ?_
  have ht : 0 ≤ 8*s/N := by positivity
  have ht' := (div_le_one hn).mpr hN
  have hw := geom_mean_le_arith_mean2_weighted (sub_nonneg.mpr ht') ht zero_le_one
    (rpow_nonneg (hx i).le (-(1:ℝ)/8)) (by ring)
  rw [one_rpow,one_mul,mul_one,← rpow_mul (hx i).le,
    show -(1:ℝ)/8 * (8*s/N) = (N:ℝ)⁻¹ * (-s) by ring] at hw
  exact hw.trans (add_le_add_right (sub_le_self _ ht) _)

theorem fixed_estimate {f : Velocity → ℝ} (hl : 0 < l) (hL : 0 < L)
    (hf : GaussianProfile l L f) (hs : 0 < s) (hN : 8*s ≤ N)
    {q : AffineMode} (hq : 1/2 ≤ ‖q‖) :
    let μ := (hf.toPositiveDensity.law : Measure Velocity)
    (∀ᵐ V ∂law μ N, 0 < empirical V q) ∧
    Integrable (fun V => empirical V q ^ (-s)) (law μ N) ∧
    (∫ V, empirical V q ^ (-s) ∂law μ N) ≤ exp (8*s*singleCost l L) := by
  intro μ
  haveI : IsProbabilityMeasure μ := inferInstanceAs
    (IsProbabilityMeasure (hf.toPositiveDensity.law : Measure Velocity))
  have hn := (show 0 < 8*s from by positivity).trans_le hN
  obtain ⟨ha,hi,hb⟩ := single_estimate hl hL hf hq
  let Z := fun v => 1 + 8*s/N * observation q v ^ (-(1:ℝ)/8)
  have hZ : Integrable Z μ := (integrable_const _).add (hi.const_mul _)
  have hz : ∀ v, 0 ≤ Z v := fun v => add_nonneg zero_le_one
    (mul_nonneg (by positivity) (rpow_nonneg (observation_nonneg q v) _))
  have hP : Integrable (fun V => ∏ i, Z (V i)) (law μ N) :=
    Integrable.fintype_prod (f := fun _ => Z) (μ := fun _ => μ) (fun _ => hZ)
  have he : ∀ᵐ V ∂law μ N, ∀ i, 0 < observation q (V i) :=
    ae_all_iff.mpr fun i => (measurePreserving_eval (fun _ : Fin N => μ) i).quasiMeasurePreserving.ae ha
  have hw : ∀ᵐ V ∂law μ N, 0 < empirical V q ∧ empirical V q ^ (-s) ≤ ∏ i, Z (V i) :=
    he.mono fun V h => product_bound h hs hN
  have hm : Measurable (fun V : Configuration N => empirical V q) := by
    unfold empirical observation
    exact (Finset.measurable_sum _ fun i _ => (continuous_weight.measurable.comp
      (measurable_pi_apply i)).mul ((((frame_continuous.comp (continuous_apply i)).inner
        (𝕜 := ℝ) continuous_const).pow 2).measurable)).div_const _
  have hI : Integrable (fun V => empirical V q ^ (-s)) (law μ N) := by
    refine hP.mono' (hm.pow_const _).aestronglyMeasurable ?_
    filter_upwards [hw] with V h
    rw [Real.norm_of_nonneg (rpow_nonneg h.1.le _)]
    exact h.2
  refine ⟨hw.mono fun V h => h.1,hI,(integral_mono_ae hI hP (hw.mono fun V h => h.2)).trans ?_⟩
  rw [integral_fintype_prod_eq_pow (ι := Fin N) (μ := μ) Z,Fintype.card_fin]
  have hz₀ : (∫ v, Z v ∂μ) ≤ exp (8*s/N * singleCost l L) := by
    unfold Z
    rw [integral_add (integrable_const _) (hi.const_mul _),integral_const,show μ.real Set.univ = 1 by simp [measureReal_def],
      one_smul,integral_const_mul]
    refine (add_le_add_left (mul_le_mul_of_nonneg_left hb (by positivity)) 1).trans ?_
    rw [add_comm]
    exact add_one_le_exp _
  refine (pow_le_pow_left₀ (integral_nonneg hz) hz₀ N).trans_eq ?_
  rw [← exp_nat_mul,← mul_assoc,mul_div_cancel₀ _ hn.ne']

end FengWangKac.Sharp.Geometry
