import FengWangKac.LargeNumbersLaw
import FengWangKac.Renyi

/-!
# Bounded empirical averages in Lemma 5.12

The square exponential estimate from Lemma 5.11 applies on the whole space
for bounded observables. We give scalar and three-dimensional versions.
-/

noncomputable section
open MeasureTheory Real Finset

namespace FengWangKac

private theorem bounded_sum_moment {B : ℝ} (hB : 0 < B) {f g : Velocity → ℝ}
    (hf : PositiveDensity f) (hm : Measurable g) (hb : ∀ v, |g v| ≤ B)
    (hz : (∫ v, g v * f v) = 0) (N : ℕ) :
    LocalMomentBound volume (tensorDensity (N := N) f) (fun V => ∑ i, g (V i))
      B⁻¹ (B * √(N : ℝ)) := by
  intro t ht
  have ht' : |t * B| ≤ 1 := by
    rw [abs_mul, abs_of_pos hB]
    exact (mul_le_mul_of_nonneg_right ht hB.le).trans_eq (inv_mul_cancel₀ hB.ne')
  have hb' (v : Velocity) : |g v / B| ≤ 1 := by
    rw [abs_div, abs_of_pos hB, div_le_one hB]
    exact hb v
  have hM : (∫ v, g v / B * f v) = 0 := by
    simp_rw [div_mul_eq_mul_div, integral_div, hz, zero_div]
  have h := empirical_observable_moment N (hm.div_const B) hb'
    (ae_of_all _ fun v => (hf.pos v).le) hf.mass ht'
  have he (V : Configuration N) : t * B * (∑ j, g (V j) / B) = t * ∑ j, g (V j) := by
    rw [← sum_div]
    field_simp
  simp only [he, hM, mul_zero, zero_add] at h
  rw [mul_right_comm B, mul_pow _ (√_), sq_sqrt (Nat.cast_nonneg _), mul_comm B t, mul_comm _ (N : ℝ)]
  exact h

theorem bounded_empirical_square (B : ℝ) (hB : 0 < B) :
    ∃ C > (0 : ℝ), ∀ {N : ℕ}, 0 < N →
      ∀ (f : Velocity → ℝ) (F : Configuration N → ℝ) (g : Velocity → ℝ),
      PositiveDensity f → EntropyPair F (tensorDensity f) → Measurable g →
      (∀ v, |g v| ≤ B) → (∫ v, g v * f v) = 0 →
      Integrable (fun V => ((∑ i, g (V i)) / N) ^ 2 * F V) ∧
        (∫ V, ((∑ i, g (V i)) / N) ^ 2 * F V) ≤
          C * (normalizedEntropy F (tensorDensity f) + 1 / N) := by
  let A := 1 + 4 * exp 1
  have hA : 0 < A := by unfold A; positivity
  refine ⟨32 * B ^ 2 * (1 + A), by positivity, ?_⟩
  intro N hN f F g hf hp hm hb hz
  have hn : (0 : ℝ) < N := by positivity
  let X (V : Configuration N) := ∑ i, g (V i)
  have hX : Measurable X := measurable_fun_sum _ fun i _ => hm.comp (measurable_pi_apply i)
  have hcap (V : Configuration N) (_ : V ∈ (Set.univ : Set (Configuration N))) :
      |X V| ≤ 4 * B⁻¹ * (B * √(N : ℝ)) ^ 2 := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i _ => hb (V i))).trans ?_)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow, sq_sqrt hn.le]
    field_simp
    linarith only [mul_pos hn hB]
  have hx : ∀ᵐ V : Configuration N ∂volume, 0 ≤ tensorDensity f V :=
    hp.pos.mono fun _ hv => hv.le
  let u (V : Configuration N) := (X V / (4 * (B * √(N : ℝ)))) ^ 2 / 2
  have hu : Measurable u := ((hX.div_const _).pow_const 2).div_const _
  have hu0 (V) : 0 ≤ u V := by unfold u; positivity
  have he := (bounded_sum_moment hB hf hm hb hz N).square_exponential
    (inv_pos.mpr hB) (by positivity) hx hp.reference_mass hX MeasurableSet.univ hcap
  simp only [Set.indicator_univ] at he
  have iu := hp.integrable_nonneg_test hu hu0 he.1
  have hd := hp.donsker_varadhan hN iu he.1
  have hl : log (∫ V, exp (u V) * tensorDensity f V) ≤ A :=
    (log_le_self (integral_nonneg_of_ae (hx.mono fun _ hv =>
      mul_nonneg (exp_pos _).le hv))).trans he.2
  have hEq : (fun V => ((∑ i, g (V i)) / N) ^ 2 * F V) =
      fun V => 32 * B ^ 2 / N * (u V * F V) := by
    funext V
    unfold u X
    rw [div_pow _ (4 * _), mul_pow (4 : ℝ), mul_pow B (√_), sq_sqrt hn.le]
    field_simp
    ring
  rw [hEq]
  refine ⟨iu.const_mul _, ?_⟩
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (hd.trans (add_le_add le_rfl hl))
    (by positivity : (0 : ℝ) ≤ 32 * B ^ 2 / N)).trans ?_
  field_simp
  linarith only [mul_nonneg (mul_nonneg hn.le hA.le) hp.entropy_nonneg]

theorem bounded_empirical_norm_sq (B : ℝ) (hB : 0 < B) :
    ∃ C > (0 : ℝ), ∀ {N : ℕ}, 0 < N →
      ∀ (f : Velocity → ℝ) (F : Configuration N → ℝ) (g : Velocity → Velocity),
      PositiveDensity f → EntropyPair F (tensorDensity f) → Measurable g →
      (∀ v, ‖g v‖ ≤ B) → (∫ v, f v • g v) = 0 →
      Integrable (fun V => ‖(N : ℝ)⁻¹ • ∑ i, g (V i)‖ ^ 2 * F V) ∧
        (∫ V, ‖(N : ℝ)⁻¹ • ∑ i, g (V i)‖ ^ 2 * F V) ≤
          C * (normalizedEntropy F (tensorDensity f) + 1 / N) := by
  obtain ⟨C, hC, hc⟩ := bounded_empirical_square B hB
  refine ⟨3 * C, by positivity, ?_⟩
  intro N hN f F g hf hp hm hb hz
  have hi : Integrable (fun v => f v • g v) := by
    refine (hf.integrable.mul_const B).mono'
      (hf.integrable.aestronglyMeasurable.smul hm.aestronglyMeasurable) ?_
    filter_upwards with v
    rw [norm_smul, Real.norm_of_nonneg (hf.pos v).le]
    exact mul_le_mul_of_nonneg_left (hb v) (hf.pos v).le
  let Y (k : Fin 3) (V : Configuration N) := ((∑ i, g (V i) k) / N) ^ 2 * F V
  have hY (k : Fin 3) : Integrable (Y k) ∧
      (∫ V, Y k V) ≤ C * (normalizedEntropy F (tensorDensity f) + 1 / N) := by
    refine hc hN f F (fun v => g v k) hf hp
      ((PiLp.continuous_apply 2 _ k).measurable.comp hm) ?_ ?_
    · intro v
      rw [← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le (g v) k).trans (hb v)
    · let P := PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) k
      have hx := P.integral_comp_comm hi
      rw [hz, map_zero] at hx
      simpa only [map_smul, smul_eq_mul, mul_comm, P, PiLp.proj_apply] using hx
  have heq : (fun V => ‖(N : ℝ)⁻¹ • ∑ i, g (V i)‖ ^ 2 * F V) = fun V => ∑ k, Y k V := by
    funext V
    rw [EuclideanSpace.norm_sq_eq, sum_mul]
    refine sum_congr rfl fun k _ => ?_
    have he : (∑ i, g (V i)) k = ∑ i, g (V i) k :=
      map_sum (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) k) (fun i => g (V i)) univ
    simp only [PiLp.smul_apply, smul_eq_mul, he, Real.norm_eq_abs, sq_abs, Y, div_eq_inv_mul]
  have iY : ∀ k ∈ univ, Integrable (Y k) := fun k _ => (hY k).1
  rw [heq, integral_finset_sum _ iY]
  refine ⟨integrable_finset_sum _ iY, (sum_le_sum fun k _ => (hY k).2).trans_eq ?_⟩
  simp [nsmul_eq_mul, mul_assoc]

end FengWangKac
