import FengWangKac.Deviation
import Mathlib.Tactic.FieldSimp

/-!
# A square exponential moment from a local moment generating function

For the partition function in Lemma 5.11 it suffices to work on a bounded
energy region. We group values of |X| / (4D) by their integer part. On the
kth interval the two tilts ±k/D give a summable majorant after integration.
This argument does not require moments of arbitrarily large order.
-/

noncomputable section

open MeasureTheory Real Finset

namespace FengWangKac

private theorem geometric_exp_bound (n : ℕ) : ∑ k ∈ range n, exp (-1) ^ k ≤ 2 := by
  have hr : exp (-1) ≤ 1 / 2 := by
    rw [exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp 1])
  have hp := pow_nonneg (exp_pos (-1)).le n
  have hs : 0 ≤ ∑ k ∈ range n, exp (-1) ^ k :=
    sum_nonneg fun _ _ => by positivity
  linarith only [geom_sum_mul (exp (-1)) n, hp, mul_le_mul_of_nonneg_left hr hs]

/-- The two exponential tilts used to control the kth interval. -/
private def squareEnvelope (D : ℝ) (k : ℕ) (x : ℝ) :=
  exp (1 - 3 * (k : ℝ) ^ 2) * (exp ((k / D) * x) + exp (-(k / D) * x))

private theorem squareEnvelope_pos (D : ℝ) (k : ℕ) (x : ℝ) : 0 < squareEnvelope D k x := by
  unfold squareEnvelope
  positivity

private theorem squareEnvelope_bound {D a x : ℝ} (hD : 0 < D)
    (hx : |x| ≤ 4 * a * D ^ 2) :
    exp ((x / (4 * D)) ^ 2 / 2) ≤
      ∑ k ∈ range (⌊a * D⌋₊ + 1), squareEnvelope D k x := by
  let y := |x| / (4 * D)
  let k := ⌊y⌋₊
  have hy : 0 ≤ y := by unfold y; positivity
  have hky : (k : ℝ) ≤ y := Nat.floor_le hy
  have hya : y ≤ a * D := (div_le_iff₀ (by positivity : 0 < 4 * D)).mpr
    (by linarith only [hx])
  have hk : k ∈ range (⌊a * D⌋₊ + 1) :=
    mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono hya))
  refine le_trans ?_ (single_le_sum (f := fun j => squareEnvelope D j x)
    (fun j _ => (squareEnvelope_pos _ _ _).le) hk)
  have hxy : (x / (4 * D)) ^ 2 = y ^ 2 := by rw [div_pow, show y = _ from rfl, div_pow, sq_abs]
  have hsq : y ^ 2 / 2 ≤ (k : ℝ) ^ 2 + 1 := by
    have hu : y ≤ (k : ℝ) + 1 := (Nat.lt_floor_add_one y).le
    linarith only [pow_le_pow_left₀ hy hu 2, sq_nonneg ((k : ℝ) - 1)]
  have htilt : 4 * (k : ℝ) ^ 2 ≤ (k / D) * |x| := by
    calc
      _ ≤ 4 * (k : ℝ) * y := by linarith only [mul_le_mul_of_nonneg_left hky (Nat.cast_nonneg k)]
      _ = _ := by unfold y; field_simp
  rw [hxy]
  dsimp only [squareEnvelope]
  calc
    _ ≤ exp (1 - 3 * (k : ℝ) ^ 2 + (k / D) * |x|) :=
      exp_le_exp.mpr (by linarith only [hsq, htilt])
    _ ≤ _ := by
      rw [exp_add]
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      rcases le_total 0 x with h | h
      · rw [abs_of_nonneg h]
        exact le_add_of_nonneg_right (exp_pos _).le
      · rw [abs_of_nonpos h, mul_neg, neg_mul]
        exact le_add_of_nonneg_left (exp_pos _).le

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X g : Ω → ℝ} {D a : ℝ}

/-- A bound on the moment generating function for a finite interval of tilts. -/
def LocalMomentBound (μ : Measure Ω) (g X : Ω → ℝ) (a D : ℝ) : Prop :=
  ∀ t : ℝ, |t| ≤ a → Integrable (fun x => exp (t * X x) * g x) μ ∧
    (∫ x, exp (t * X x) * g x ∂μ) ≤ exp ((D * t) ^ 2)

private theorem squareEnvelope_integral (hD : 0 < D) (ha : 0 < a)
    (hm : LocalMomentBound μ g X a D) (k : ℕ) (hk : k ∈ range (⌊a * D⌋₊ + 1)) :
    Integrable (fun x => squareEnvelope D k (X x) * g x) μ ∧
    (∫ x, squareEnvelope D k (X x) * g x ∂μ) ≤ 2 * exp 1 * exp (-1) ^ k := by
  have hk' : (k : ℝ) ≤ a * D := by
    exact le_trans (Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp hk)))
      (Nat.floor_le (by positivity))
  have ht : |(k : ℝ) / D| ≤ a := by
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ k / D)]
    exact (div_le_iff₀ hD).mpr hk'
  obtain ⟨ip, hp⟩ := hm _ ht
  obtain ⟨im, hn⟩ := hm _ ((abs_neg _).trans_le ht)
  rw [mul_div_cancel₀ _ hD.ne'] at hp
  rw [mul_neg, mul_div_cancel₀ _ hD.ne', neg_sq] at hn
  simp only [squareEnvelope, mul_assoc, add_mul]
  refine ⟨(ip.add im).const_mul _, ?_⟩
  rw [integral_const_mul, integral_add ip im]
  refine (mul_le_mul_of_nonneg_left (add_le_add hp hn) (exp_pos _).le).trans ?_
  rw [← two_mul, mul_left_comm, ← exp_add, ← exp_nat_mul, ← exp_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
  have hsq : (k : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow (by decide) k
  exact exp_le_exp.mpr (by linarith only [hsq, sq_nonneg (k : ℝ)])

/-- A square exponential estimate on any measurable region with a deterministic
bound for X. Only the original exponential moments, with no restriction of
the integration domain, are used as hypotheses. -/
theorem LocalMomentBound.square_exponential (hm : LocalMomentBound μ g X a D)
    (ha : 0 < a) (hD : 0 < D) (hg : ∀ᵐ x ∂μ, 0 ≤ g x) (h1 : (∫ x, g x ∂μ) = 1)
    (hX : Measurable X) {S : Set Ω} (hS : MeasurableSet S)
    (hcap : ∀ x ∈ S, |X x| ≤ 4 * a * D ^ 2) :
    Integrable (fun x => exp (S.indicator (fun y => (X y / (4 * D)) ^ 2 / 2) x) * g x) μ ∧
    (∫ x, exp (S.indicator (fun y => (X y / (4 * D)) ^ 2 / 2) x) * g x ∂μ) ≤
      1 + 4 * exp 1 := by
  let s := range (⌊a * D⌋₊ + 1)
  let Y (k : ℕ) (x : Ω) := squareEnvelope D k (X x) * g x
  let U := S.indicator (fun y => (X y / (4 * D)) ^ 2 / 2)
  have ig := Integrable.of_integral_ne_zero (h1.trans_ne one_ne_zero)
  have iY : ∀ k ∈ s, Integrable (Y k) μ := fun k hk => (squareEnvelope_integral hD ha hm k hk).1
  have hsum : Integrable (fun x => ∑ k ∈ s, Y k x) μ := integrable_finset_sum _ iY
  have iA : Integrable (fun x => g x + ∑ k ∈ s, Y k x) μ := ig.add hsum
  have hA : ∀ᵐ x ∂μ, ‖exp (U x) * g x‖ ≤ g x + ∑ k ∈ s, Y k x := by
    filter_upwards [hg] with x hx
    rw [Real.norm_of_nonneg (mul_nonneg (exp_pos _).le hx)]
    by_cases h : x ∈ S
    · rw [show U x = _ from Set.indicator_of_mem h _]
      apply le_add_of_nonneg_of_le hx
      simpa only [sum_mul, s, Y] using
        mul_le_mul_of_nonneg_right (squareEnvelope_bound hD (hcap x h)) hx
    · rw [show U x = 0 from Set.indicator_of_notMem h _, exp_zero, one_mul]
      exact le_add_of_nonneg_right (sum_nonneg fun k _ => mul_nonneg (squareEnvelope_pos _ _ _).le hx)
  have hu : Measurable U := (((hX.div_const _).pow_const 2).div_const _).indicator hS
  have iu := iA.mono' (hu.exp.aestronglyMeasurable.mul ig.aestronglyMeasurable) hA
  refine ⟨iu, (integral_mono_ae iu iA (hA.mono fun _ hx => (le_abs_self _).trans hx)).trans ?_⟩
  rw [integral_add ig hsum, h1, integral_finset_sum _ iY]
  refine add_le_add le_rfl ((sum_le_sum (fun k hk =>
    (squareEnvelope_integral hD ha hm k hk).2)).trans ?_)
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (geometric_exp_bound _) (by positivity)).trans_eq (by ring)

end FengWangKac
