import FengWangKac.BoltzmannHSLhFlux

/-! # A signed power test for the score -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Fisher.Clipped
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport

open Appendix.ClassicalUpgrade Higher
variable {i j : Fin 3} {ξ η₀ : Velocity} {Λ α η₁ κ n₀ : ℝ}
variable {u : ℝ → Velocity → ℝ}
variable {v₀ v w x y z X Y Z U D' : Velocity} {e d : Direction} {f g : Velocity → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ η γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ}
variable {q p : ℝ} {b : Angular} {W : Pair → ℝ} {S : Shell}


def powerTest (q s : ℝ) := s * |s|^(q-2)

theorem powerTest_pos (q : ℝ) (hs : 0 < s) :
    powerTest q s = s^(q-1) := by
  rw [powerTest,abs_of_pos hs,show q-1 = 1+(q-2) by ring,rpow_add hs,rpow_one]

theorem powerTest_neg (q : ℝ) (hs : s < 0) :
    powerTest q s = -(-s)^(q-1) := by
  rw [powerTest,abs_of_neg hs,show q-1 = 1+(q-2) by ring,rpow_add (neg_pos.mpr hs),rpow_one]
  ring

theorem powerTest_deriv (hq : 2 < q) (s : ℝ) :
    HasDerivAt (powerTest q) ((q-1) * |s|^(q-2)) s := by
  rcases lt_trichotomy 0 s with hs | rfl | hs
  · have hd := Real.hasDerivAt_rpow_const (x := s) (p := q-1) (.inl hs.ne')
    rw [show q-1-1 = q-2 by ring] at hd
    rw [abs_of_pos hs]
    exact hd.congr_of_eventuallyEq ((eventually_gt_nhds hs).mono fun _ h => powerTest_pos _ h)
  · have he : Continuous (fun x : ℝ => |x|^(q-2)) :=
      continuous_abs.rpow_const (fun _ => Or.inr (by linarith))
    have hh : Tendsto (fun x : ℝ => |x|^(q-2)) (𝓝[≠] 0) (𝓝 (|0|^(q-2))) :=
      he.continuousAt.continuousWithinAt.tendsto
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hz : |(0:ℝ)|^(q-2) = 0 := by rw [abs_zero,Real.zero_rpow (by linarith)]
    rw [hz,mul_zero]
    rw [hz] at hh
    refine hh.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : t ≠ 0 := ht
    simp [powerTest,ht']
  have hd := (((hasDerivAt_id' s).neg).rpow_const (p := q-1)
    (.inl (by simp [hs.ne]))).neg
  rw [show q-1-1 = q-2 by ring,neg_one_mul,neg_mul,neg_neg] at hd
  rw [abs_of_neg hs]
  exact hd.congr_of_eventuallyEq ((eventually_lt_nhds hs).mono fun _ h => powerTest_neg _ h)

theorem powerTest_mul (hq : 2 < q) (s : ℝ) : s * powerTest q s = |s|^q := by
  by_cases hs : s = 0
  · simp [hs,Real.zero_rpow (by linarith : q ≠ 0)]
  rw [powerTest,← mul_assoc,← sq,← sq_abs,← Real.rpow_two,
    ← Real.rpow_add (abs_pos.mpr hs),show 2+(q-2) = q by ring]

theorem powerTest_diff (hq : 2 < q) (hu : q < 3) (hM : 1 ≤ M)
    (hs : |s| ≤ M) (ht : |t| ≤ M) :
    |powerTest q t - powerTest q s| ≤ 2*M * |t-s| := by
  rw [← Real.norm_eq_abs,← Real.norm_eq_abs (t-s)]
  refine (convex_Icc (-M) M).norm_image_sub_le_of_norm_deriv_le
    (fun x _ => (powerTest_deriv hq x).differentiableAt) ?_ (abs_le.mp hs) (abs_le.mp ht)
  intro x hx
  rw [(powerTest_deriv hq x).deriv,norm_mul,Real.norm_of_nonneg (by linarith : 0 ≤ q-1),
    Real.norm_of_nonneg (by positivity : 0 ≤ |x|^(q-2))]
  exact mul_le_mul (by linarith) ((Real.rpow_le_rpow (abs_nonneg _) (abs_le.mpr hx)
    (by linarith : 0 ≤ q-2)).trans ((Real.rpow_le_rpow_of_exponent_le hM
      (by linarith : q-2 ≤ 1)).trans_eq (Real.rpow_one _))) (by positivity) (by norm_num)

theorem powerTest_bound (hq : 2 < q) (hu : q < 3) (hM : 1 ≤ M)
    (hs : |s| ≤ M) : |powerTest q s| ≤ M^2 := by
  rw [powerTest,abs_mul,abs_of_nonneg (by positivity : 0 ≤ |s|^(q-2)),sq]
  exact mul_le_mul hs ((Real.rpow_le_rpow (abs_nonneg _) hs (by linarith : 0 ≤ q-2)).trans
    ((Real.rpow_le_rpow_of_exponent_le hM (by linarith : q-2 ≤ 1)).trans_eq
      (Real.rpow_one _))) (by positivity) (by linarith)

theorem powerTest_field (hf : LogSlice f c C a A L) (i : Fin 3) (hq : 2 < q) (hu : q < 3) :
    Field (powerTest q ∘ axis f i) (16*(1+L)^2) := by
  have hl := hf.logControl.nonneg
  have hp (v : Velocity) : 1 ≤ (1+L)*bracket v := one_le_mul_of_one_le_of_one_le
    (by linarith) (bracket_ge_one v)
  have hb (v : Velocity) : |axis f i v| ≤ (1+L)*bracket v := (axis_le hf.logControl i v).trans
    (mul_le_mul_of_nonneg_right (by linarith) (bracket_pos _).le)
  refine ⟨by positivity,(show Differentiable ℝ (powerTest q) from
    fun s => (powerTest_deriv hq s).differentiableAt).continuous.comp (axis_cont hf i),?_,?_⟩
  · intro v
    refine (powerTest_bound hq hu (hp v) (hb v)).trans ?_
    rw [mul_pow]
    exact mul_le_mul (by linarith [sq_nonneg (1+L)])
      (pow_le_pow_right₀ (bracket_ge_one v) (by decide : 2 ≤ 4))
      (by positivity) (by positivity)
  intro v x hx
  have hv : |axis f i v| ≤ 2*((1+L)*bracket v) := (hb v).trans (by linarith [hp v])
  have hw : |axis f i (v+x)| ≤ 2*((1+L)*bracket v) := (hb _).trans
    ((mul_le_mul_of_nonneg_left (local_bracket hx v) (by positivity : 0 ≤ 1+L)).trans_eq (by ring))
  have hi : |axis f i (v+x) - axis f i v| ≤ L*(2*bracket v)^2*‖x‖ := by
    rw [← Real.norm_eq_abs,axis,axis,← ContinuousLinearMap.sub_apply]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [norm_basis,mul_one]
    exact local_log hf.logControl hx v
  have hh := bracket_ge_one v
  refine (powerTest_diff hq hu (by linarith [hp v]) hv hw).trans
    ((mul_le_mul_of_nonneg_left hi (by positivity)).trans ?_)
  rw [show 2*(2*((1+L)*bracket v))*(L*(2*bracket v)^2*‖x‖) =
    16*((1+L)*L)*bracket v^3*‖x‖ by ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (by nlinarith [sq_nonneg L])
    (pow_le_pow_right₀ hh (by decide : 3 ≤ 4)) (by positivity) (by positivity)) (norm_nonneg _)

end Fisher.Clipped
end FengWangKac.Boltzmann
