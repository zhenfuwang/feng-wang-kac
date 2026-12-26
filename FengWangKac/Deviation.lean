import FengWangKac.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exponential concentration for the empirical observables (Lemma 5.4)

We use the maximum norm on a finite family of real observables. The exponential
rate depends only on the threshold when each observable takes values in [-1, 1].
-/

noncomputable section

open MeasureTheory Real

namespace FengWangKac

/-- A deviation by at least δ in some coordinate of the empirical mean. -/
def deviationEvent {ι : Type*} (ζ : ι → Velocity → ℝ) (f : Velocity → ℝ)
    (δ : ℝ) (N : ℕ) : Set (Configuration N) :=
  {V | ∃ i, δ ≤ |(∑ j, ζ i (V j)) / N - ∫ v, ζ i v * f v|}

variable {ι : Type*} [Fintype ι] {ζ : ι → Velocity → ℝ}
    {f : Velocity → ℝ} {δ : ℝ} {N : ℕ}

theorem measurableSet_deviationEvent (hm : ∀ i, Measurable (ζ i)) :
    MeasurableSet (deviationEvent ζ f δ N) := by
  rw [deviationEvent, Set.setOf_exists]
  refine MeasurableSet.iUnion fun i => measurableSet_le measurable_const ?_
  have hsum : Measurable (fun V : Configuration N => ∑ j, ζ i (V j)) :=
    Finset.measurable_fun_sum _ fun j _ => (hm i).comp (measurable_pi_apply j)
  exact continuous_abs.measurable.comp ((hsum.div_const _).sub_const _)

/-- Exponential tilt small enough to use a quadratic upper bound for exp. -/
def deviationTilt (δ : ℝ) : ℝ := min 1 (δ / 2)

/-- Rate in the exponential bound of Lemma 5.4. -/
def deviationRate (δ : ℝ) : ℝ := deviationTilt δ * δ / 2

theorem deviationTilt_pos (hδ : 0 < δ) : 0 < deviationTilt δ := by
  unfold deviationTilt
  positivity

theorem deviationRate_pos (hδ : 0 < δ) : 0 < deviationRate δ :=
  half_pos (mul_pos (deviationTilt_pos hδ) hδ)

variable {h : Velocity → ℝ} {t : ℝ}

/-- Quadratic upper bound on the one-particle exponential moment. -/
theorem bounded_observable_moment (hm : Measurable h) (hb : ∀ v, |h v| ≤ 1)
    (hf : ∀ᵐ v ∂volume, 0 ≤ f v) (h1 : (∫ v, f v) = 1) (ht : |t| ≤ 1) :
    Integrable (fun v => exp (t * h v) * f v) ∧
      (∫ v, exp (t * h v) * f v) ≤ exp (t * (∫ v, h v * f v) + t ^ 2) := by
  have iF : Integrable f := Integrable.of_integral_ne_zero (h1.trans_ne one_ne_zero)
  have iH : Integrable (fun v => h v * f v) :=
    iF.bdd_mul' hm.aestronglyMeasurable (c := 1) (ae_of_all _ fun v => by
      rw [Real.norm_eq_abs]
      exact hb v)
  have hmul (v : Velocity) : |t * h v| ≤ |t| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hb v)
  have iE : Integrable (fun v => exp (t * h v) * f v) :=
    iF.bdd_mul' (hm.const_mul t).exp.aestronglyMeasurable (c := exp 1)
      (ae_of_all _ fun v => by
        rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
        exact exp_le_exp.mpr ((le_abs_self _).trans ((hmul v).trans ht)))
  refine ⟨iE, ?_⟩
  calc
    _ ≤ ∫ v, t * (h v * f v) + (t ^ 2 + 1) * f v := by
      refine integral_mono_ae iE ((iH.const_mul t).add (iF.const_mul _)) ?_
      filter_upwards [hf] with v hv
      have hE := (le_abs_self _).trans
        (abs_exp_sub_one_sub_id_le ((hmul v).trans ht))
      have hsq := sq_le_sq.mpr (hmul v)
      have hupper : exp (t * h v) ≤ t * h v + (t ^ 2 + 1) := by linarith only [hE, hsq]
      convert mul_le_mul_of_nonneg_right hupper hv using 1
      ring
    _ = t * (∫ v, h v * f v) + t ^ 2 + 1 := by
      rw [integral_add (iH.const_mul t) (iF.const_mul _), integral_const_mul,
        integral_const_mul, h1, mul_one, add_assoc]
    _ ≤ _ := add_one_le_exp _

/-- The empirical exponential moment factors as an Nth power, by tensorization. -/
theorem empirical_observable_moment (N : ℕ) (hm : Measurable h) (hb : ∀ v, |h v| ≤ 1)
    (hf : ∀ᵐ v ∂volume, 0 ≤ f v) (h1 : (∫ v, f v) = 1) (ht : |t| ≤ 1) :
    Integrable (fun V : Configuration N =>
      exp (t * (∑ j, h (V j))) * tensorDensity f V) ∧
    (∫ V : Configuration N, exp (t * (∑ j, h (V j))) * tensorDensity f V) ≤
      exp (N * (t * (∫ v, h v * f v) + t ^ 2)) := by
  obtain ⟨hi, hM⟩ := bounded_observable_moment hm hb hf h1 ht
  have heq : (fun V : Configuration N => exp (t * (∑ j, h (V j))) * tensorDensity f V) =
      tensorDensity (fun v => exp (t * h v) * f v) := by
    funext V
    simp only [tensorDensity, Finset.mul_sum, exp_sum, Finset.prod_mul_distrib]
  rw [heq, integral_tensorDensity, exp_nat_mul]
  refine ⟨tensorDensity_integrable hi, pow_le_pow_left₀ ?_ hM N⟩
  exact integral_nonneg_of_ae (hf.mono fun _ hv => mul_nonneg (exp_pos _).le hv)

/-- Exponential majorant for either tail, using t equal to the chosen tilt or its
negative. Its mass decays exponentially in N for both choices. -/
private def tailMajorant (h f : Velocity → ℝ) (δ t : ℝ) (V : Configuration N) : ℝ :=
  exp (-N * (deviationTilt δ * δ + t * (∫ v, h v * f v))) *
    (exp (t * (∑ j, h (V j))) * tensorDensity f V)

private theorem tailMajorant_bound (N : ℕ) (hδ : 0 < δ)
    (hm : Measurable h) (hb : ∀ v, |h v| ≤ 1)
    (hf : ∀ᵐ v ∂volume, 0 ≤ f v) (h1 : (∫ v, f v) = 1) (ht : |t| = deviationTilt δ) :
    Integrable (tailMajorant (N := N) h f δ t) ∧
    (∫ V : Configuration N, tailMajorant h f δ t V) ≤ exp (-deviationRate δ * N) := by
  have hsmall : |t| ≤ 1 := ht.trans_le (min_le_left _ _)
  obtain ⟨hi, hM⟩ := empirical_observable_moment N hm hb hf h1 hsmall
  have hs : t ^ 2 ≤ deviationRate δ := by
    rw [← sq_abs t, ht, sq, deviationRate, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) (deviationTilt_pos hδ).le
  unfold tailMajorant
  refine ⟨hi.const_mul _, ?_⟩
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hM (exp_pos _).le).trans ?_
  rw [← exp_add, exp_le_exp]
  have hsn := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg N)
  unfold deviationRate at hsn ⊢
  linarith only [hsn]

private theorem tailMajorant_nonneg {V : Configuration N} (hV : 0 ≤ tensorDensity f V) :
    0 ≤ tailMajorant h f δ t V :=
  mul_nonneg (exp_pos _).le (mul_nonneg (exp_pos _).le hV)

private theorem le_tailMajorant {V : Configuration N} (hV : 0 ≤ tensorDensity f V)
    (ht : (N : ℝ) * (deviationTilt δ * δ + t * (∫ v, h v * f v)) ≤
      t * (∑ j, h (V j))) :
    tensorDensity f V ≤ tailMajorant h f δ t V := by
  rw [tailMajorant, ← mul_assoc, ← exp_add, neg_mul]
  exact le_mul_of_one_le_left hV (one_le_exp (by rw [neg_add_eq_sub]; exact sub_nonneg.mpr ht))

private theorem two_tails_cover {V : Configuration N} (hN : 0 < N) (hδ : 0 < δ)
    (hV : 0 ≤ tensorDensity f V)
    (hbad : δ ≤ |(∑ j, h (V j)) / N - ∫ v, h v * f v|) :
    tensorDensity f V ≤ tailMajorant h f δ (deviationTilt δ) V +
      tailMajorant h f δ (-deviationTilt δ) V := by
  have hNR : (0 : ℝ) < N := by positivity
  have ht := (deviationTilt_pos hδ).le
  rcases le_abs.mp hbad with hpos | hneg
  · apply le_add_of_le_of_nonneg _ (tailMajorant_nonneg hV)
    apply le_tailMajorant hV
    have hsum := (le_div_iff₀ hNR).mp (le_sub_iff_add_le.mp hpos)
    linarith only [mul_le_mul_of_nonneg_left hsum ht]
  · apply le_add_of_nonneg_of_le (tailMajorant_nonneg hV)
    apply le_tailMajorant hV
    rw [neg_sub] at hneg
    have hsum := (div_le_iff₀ hNR).mp (le_sub_comm.mp hneg)
    linarith only [mul_le_mul_of_nonneg_left hsum ht]

/-- Lemma 5.4 for a finite family of observables bounded by one. Both constants
are independent of the one-particle probability density. -/
theorem deviationEvent_bound (hN : 0 < N) (hδ : 0 < δ)
    (hm : ∀ i, Measurable (ζ i)) (hb : ∀ i v, |ζ i v| ≤ 1)
    (hf : ∀ᵐ v ∂volume, 0 ≤ f v) (h1 : (∫ v, f v) = 1) :
    (∫ V in deviationEvent ζ f δ N, tensorDensity f V) ≤
      2 * Fintype.card ι * exp (-deviationRate δ * N) := by
  let t := deviationTilt δ
  let A (i : ι) (V : Configuration N) :=
    tailMajorant (ζ i) f δ t V + tailMajorant (ζ i) f δ (-t) V
  have hA (i : ι) : Integrable (A i) ∧
      (∫ V, A i V) ≤ 2 * exp (-deviationRate δ * N) := by
    have ht : |t| = deviationTilt δ := abs_of_pos (deviationTilt_pos hδ)
    obtain ⟨ip, hp⟩ := tailMajorant_bound N hδ (hm i) (hb i) hf h1 ht
    obtain ⟨im, hm'⟩ := tailMajorant_bound N hδ (hm i) (hb i) hf h1 ((abs_neg t).trans ht)
    refine ⟨ip.add im, ?_⟩
    unfold A
    rw [integral_add ip im, two_mul]
    exact add_le_add hp hm'
  have hpt : ∀ᵐ V : Configuration N ∂volume, ∀ i, 0 ≤ f (V i) :=
    Filter.eventually_all.mpr fun i =>
      (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin N => (volume : Measure Velocity))
        (i := i)).eventually hf
  have hB : MeasurableSet (deviationEvent ζ f δ N) := measurableSet_deviationEvent hm
  have iF : Integrable f := Integrable.of_integral_ne_zero (h1.trans_ne one_ne_zero)
  have iA : ∀ i ∈ (Finset.univ : Finset ι), Integrable (A i) := fun i _ => (hA i).1
  rw [← integral_indicator hB]
  calc
    _ ≤ ∫ V, ∑ i, A i V := by
      refine integral_mono_ae ((tensorDensity_integrable iF).indicator hB)
        (integrable_finset_sum _ iA) ?_
      filter_upwards [hpt] with V hv
      have hV : 0 ≤ tensorDensity f V := Finset.prod_nonneg fun j _ => hv j
      have hpos : ∀ i ∈ (Finset.univ : Finset ι), 0 ≤ A i V :=
        fun _ _ => add_nonneg (tailMajorant_nonneg hV) (tailMajorant_nonneg hV)
      by_cases hbad : V ∈ deviationEvent ζ f δ N
      · rw [Set.indicator_of_mem hbad]
        obtain ⟨i, hi⟩ := hbad
        exact (two_tails_cover hN hδ hV hi).trans
          (Finset.single_le_sum hpos (Finset.mem_univ i))
      · rw [Set.indicator_of_notMem hbad]
        exact Finset.sum_nonneg hpos
    _ ≤ ∑ _i : ι, 2 * exp (-deviationRate δ * N) := by
      rw [integral_finset_sum _ iA]
      exact Finset.sum_le_sum fun i _ => (hA i).2
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

end FengWangKac
