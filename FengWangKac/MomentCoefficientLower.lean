import FengWangKac.LandauCoercivity
import FengWangKac.Flux

/-!
# Uniform coercivity from a moment and a density bound

A fixed ball holds at least half of the probability. Normalizing the
restriction to the ball costs a factor of at most two, and the resulting
family admits a common integrable envelope. Applying anisotropic
coercivity to this family gives a uniform lower bound for the original
quadratic form. Any moment of positive integral order suffices.
-/

noncomputable section
open MeasureTheory Real Metric Set
open scoped InnerProductSpace

namespace FengWangKac.MomentCoefficient

variable {f : Velocity → ℝ} {M : ℝ} {n : ℕ}

private theorem retained_mass (hN : n ≠ 0) (hn : ∀ w, 0 ≤ f w) (hm : (∫ w, f w) = 1)
    (hi : Integrable (fun w => bracket w ^ n * f w))
    (hM : (∫ w, bracket w ^ n * f w) ≤ M) :
    1 / 2 ≤ ∫ w, (closedBall (0 : Velocity) (2 * |M| + 1)).indicator f w := by
  let R := 2 * |M| + 1
  let S := closedBall (0 : Velocity) R
  have hR : 0 < R := by unfold R; positivity
  have hf := Integrable.of_integral_ne_zero (hm.trans_ne one_ne_zero)
  have hs := hf.indicator (show MeasurableSet S from measurableSet_closedBall)
  have he (w : Velocity) :
      R * f w ≤ R * S.indicator f w + bracket w ^ n * f w := by
    by_cases hw : w ∈ S
    · rw [indicator_of_mem hw]
      exact le_add_of_nonneg_right (mul_nonneg (pow_nonneg (bracket_pos w).le _) (hn _))
    · have hb : R ≤ bracket w := (not_le.mp (by
        simpa only [S,mem_closedBall,dist_zero_right] using hw : ¬ ‖w‖ ≤ R)).le.trans
        (norm_le_bracket _)
      rw [indicator_of_notMem hw,mul_zero,zero_add]
      exact mul_le_mul_of_nonneg_right (hb.trans (le_self_pow₀ (bracket_ge_one w) hN)) (hn _)
  have hz := integral_mono (hf.const_mul R) ((hs.const_mul R).add hi) he
  rw [integral_add' (hs.const_mul R) hi,integral_const_mul,integral_const_mul,hm] at hz
  apply le_of_mul_le_mul_left _ hR
  change R * (1 / 2) ≤ R * ∫ w, S.indicator f w
  have ht : M ≤ R / 2 := by unfold R; linarith [le_abs_self M]
  linarith only [hz,hM,ht]

theorem lower (K M : ℝ) {n : ℕ} (hN : n ≠ 0) :
    ∃ c > (0 : ℝ), ∀ f : Velocity → ℝ, (∀ w, 0 ≤ f w) → (∫ w, f w) = 1 →
      (∀ w, f w ≤ K) → Integrable (fun w => bracket w ^ n * f w) →
      (∫ w, bracket w ^ n * f w) ≤ M → ∀ v p : Velocity,
      Integrable (fun w => ⟪p,coulomb (v-w) p⟫_ℝ * f w) →
      c * (‖p‖ ^ 2 + ‖cross v p‖ ^ 2) / bracket v ^ 3 ≤ landauQuadratic f v p := by
  let S := closedBall (0 : Velocity) (2 * |M| + 1)
  have hS : MeasurableSet S := measurableSet_closedBall
  let g := S.indicator (fun _ => 2 * |K|)
  have hg : Integrable g :=
    (integrableOn_const (isCompact_closedBall _ _).measure_ne_top).integrable_indicator hS
  have hgn : ∀ w, 0 ≤ g w := indicator_nonneg fun _ _ => by positivity
  obtain ⟨c,hc,h⟩ := landau_anisotropic_lower hg hgn
  refine ⟨c / 2,half_pos hc,fun f hn hm hb hi hM v p hx => ?_⟩
  let q := ∫ w, S.indicator f w
  let u (w : Velocity) := S.indicator f w / q
  have hq : 1 / 2 ≤ q := retained_mass hN hn hm hi hM
  have hq' : 0 < q := lt_of_lt_of_le (by norm_num) hq
  have hun (w : Velocity) : 0 ≤ u w :=
    div_nonneg (indicator_nonneg (fun w _ => hn w) _) hq'.le
  have hum : (∫ w, u w) = 1 := by
    unfold u
    rw [integral_div]
    exact div_self hq'.ne'
  have hu (w : Velocity) : u w ≤ 2 * f w := by
    unfold u
    by_cases hw : w ∈ S
    · rw [indicator_of_mem hw,div_le_iff₀ hq']
      linarith only [mul_le_mul_of_nonneg_left hq (hn w)]
    · rw [indicator_of_notMem hw,zero_div]
      exact mul_nonneg zero_le_two (hn _)
  have hug : ∀ᵐ w ∂volume, u w ≤ g w := by
    filter_upwards with w
    by_cases hw : w ∈ S
    · rw [show g w = 2 * |K| from indicator_of_mem hw _]
      exact (hu w).trans (mul_le_mul_of_nonneg_left ((hb w).trans (le_abs_self K)) zero_le_two)
    · simp [g,u,indicator_of_notMem hw]
  have hui : Integrable (fun w => ⟪p,coulomb (v-w) p⟫_ℝ * u w) := by
    refine ((hx.indicator hS).div_const q).congr ?_
    filter_upwards with w
    by_cases hw : w ∈ S
    · simp only [indicator_of_mem hw,u,mul_div_assoc]
    · simp [u,indicator_of_notMem hw]
  have he : landauQuadratic u v p ≤ 2 * landauQuadratic f v p := by
    unfold landauQuadratic
    rw [← integral_const_mul]
    apply integral_mono hui (hx.const_mul 2)
    intro w
    dsimp only
    rw [mul_left_comm (2 : ℝ)]
    exact mul_le_mul_of_nonneg_left (hu w) (coulomb_nonneg _ _)
  calc
    _ = c * (‖p‖ ^ 2 + ‖cross v p‖ ^ 2) / bracket v ^ 3 / 2 := by ring
    _ ≤ _ := (div_le_iff₀' zero_lt_two).mpr ((h u hun hum hug v p hui).trans he)

end FengWangKac.MomentCoefficient
