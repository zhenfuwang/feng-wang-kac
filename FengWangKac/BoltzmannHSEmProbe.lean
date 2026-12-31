import FengWangKac.BoltzmannHSEmFar

/-! # Bounds for the inverse radial probe on two length scales -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Critical
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}

namespace Moderate
open Fisher.LocalCap

variable {i : Fin 3} {v₀ : Velocity} {P Q I J H Y m : ℝ}

open Fisher.Clipped Higher

theorem probe_bound (hr : 0 < r) (i : Fin 3) (v₀ v : Velocity) (hs : 0 < s)
    (he : s^2 ≤ Fisher.Clipped.radius r (v-v₀)) :
    |probe i (5/4) r v₀ v| ≤ s^(-3/2:ℝ) := by
  have hh := Fisher.Clipped.radius_pos hr (v-v₀)
  have hp : |Fisher.Clipped.projection i (v-v₀)| ≤ Fisher.Clipped.radius r (v-v₀)^(1/2:ℝ) := by
    rw [← Real.sqrt_eq_rpow,Real.le_sqrt (abs_nonneg _) hh.le,sq_abs]
    exact projection_sq _ _ _
  rw [probe,current,abs_mul,abs_of_pos (inverse_pos hr _ _)]
  refine (mul_le_mul_of_nonneg_right hp (inverse_pos hr _ _).le).trans ?_
  rw [inverse,← Real.rpow_add hh]
  have hx := Real.rpow_le_rpow_of_nonpos (pow_pos hs 2) he
    (show (1/2:ℝ) + -(5/4) ≤ 0 by norm_num)
  refine hx.trans_eq ?_
  rw [← Real.rpow_natCast_mul hs.le]
  norm_num

theorem basis_bound (f : Velocity → ℝ) (v : Velocity) (i : Fin 3) :
    |fderiv ℝ (logDensity f) v (basis i)| ≤ ‖logGradient f v‖ := by
  rw [← Real.norm_eq_abs,Fisher.score_norm]
  simpa only [norm_basis,mul_one] using (fderiv ℝ (logDensity f) v).le_opNorm (basis i)

def nearCost (f : Velocity → ℝ) (v₀ : Velocity) (a R : ℝ) :=
  (closedBall v₀ R).indicator (fun v => a * f v + a⁻¹ * FisherAt f v)

def farCost (f : Velocity → ℝ) (v₀ : Velocity) (R : ℝ) (v : Velocity) :=
  FisherAt f v + remote v₀ R v + f v^3

def charge (f : Velocity → ℝ) (v₀ : Velocity) (a r R : ℝ) (v : Velocity) :=
  r^(-3/2:ℝ) * nearCost f v₀ a R v + (√R)⁻¹ * farCost f v₀ R v

theorem nearCost_nonneg (hf : PositiveDensity f) (ha : 0 < a) (v₀ : Velocity) (R : ℝ)
    (v : Velocity) : 0 ≤ nearCost f v₀ a R v := by
  unfold nearCost
  exact indicator_nonneg (fun w _ => add_nonneg (mul_nonneg ha.le (hf.pos _).le)
    (mul_nonneg (inv_nonneg.mpr ha.le) (fisherAt_pos hf w))) _

theorem farCost_nonneg (hf : PositiveDensity f) (hR : 0 < R) (v₀ v : Velocity) :
    0 ≤ farCost f v₀ R v :=
  add_nonneg (add_nonneg (fisherAt_pos hf _) (remote_nonneg _ hR _)) (pow_nonneg (hf.pos _).le _)

theorem score_charge (hf : PositiveDensity f) (ha : 0 < a) (hr : 0 < r)
    (hR : 0 < R) (v₀ v : Velocity) (i : Fin 3) :
    f v * (‖logGradient f v‖ * |probe i (5/4) r v₀ v|) ≤ charge f v₀ a r R v := by
  have hp := hf.pos v
  rw [charge]
  by_cases hv : v ∈ closedBall v₀ R
  · refine le_add_of_le_of_nonneg ?_
      (mul_nonneg (by positivity) (farCost_nonneg hf hR _ _))
    rw [nearCost,indicator_of_mem hv,FisherAt]
    have hh := probe_bound hr i v₀ v hr (le_add_of_nonneg_right (sq_nonneg _))
    have ha' : ‖logGradient f v‖ ≤ a + a⁻¹ * ‖logGradient f v‖^2 := by
      rw [inv_mul_eq_div,← sub_le_iff_le_add',le_div_iff₀ ha]
      nlinarith [sq_nonneg (‖logGradient f v‖-a)]
    linarith only [mul_le_mul_of_nonneg_left
      (mul_le_mul ha' hh (abs_nonneg _) (by positivity)) hp.le]
  refine le_add_of_nonneg_of_le (mul_nonneg (by positivity) (nearCost_nonneg hf ha _ _ _)) ?_
  have hz : R < ‖v-v₀‖ := by rwa [mem_closedBall,dist_eq_norm,not_le] at hv
  have hh := probe_bound hr i v₀ v (hR.trans hz) (le_add_of_nonneg_left (sq_nonneg _))
  have he := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [← Real.rpow_mul_natCast (norm_nonneg _),
    show (-3/2:ℝ)*((2:ℕ):ℝ) = -3 by norm_num] at he
  have hm := remote_bound hp.le hR hv
  have hu : (√R * |probe i (5/4) r v₀ v|)^2 ≤ R * ‖v-v₀‖^(-3:ℝ) := by
    rw [mul_pow,Real.sq_sqrt hR.le]
    exact mul_le_mul_of_nonneg_left he hR.le
  rw [← mul_le_mul_iff_right₀ (Real.sqrt_pos.mpr hR),mul_inv_cancel_left₀
    (Real.sqrt_pos.mpr hR).ne',farCost,FisherAt]
  have hq : ‖logGradient f v‖ * (√R * |probe i (5/4) r v₀ v|) ≤
      ‖logGradient f v‖^2 + R * ‖v-v₀‖^(-3:ℝ) := by
    linarith only [hu,sq_nonneg (‖logGradient f v‖-√R * |probe i (5/4) r v₀ v|),
      sq_nonneg ‖logGradient f v‖,sq_nonneg (√R * |probe i (5/4) r v₀ v|)]
  linarith only [mul_le_mul_of_nonneg_left hq hp.le,hm]

end Moderate


end FengWangKac.Boltzmann.Continuation.Critical
