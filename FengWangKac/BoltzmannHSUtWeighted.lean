import FengWangKac.BoltzmannHSEkDualCollision
import FengWangKac.BoltzmannHSLmFatou

/-! # Fisher control of angular variation with a quartic Relaxation.weight -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity.StrongLimit
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P N G Z V σ d₀ p q τ₀ η₀ : ℝ}
variable {t Λ I : ℝ} {X₀ : Spin}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
open Fisher Fisher.Temporal
def load (v w : Velocity) : ℝ := (2 + ‖v‖^2 + ‖w‖^2)^2

theorem load_nn (v w : Velocity) : 0 ≤ load v w := by unfold load; positivity

theorem load_le (hγ : VerySoft γ) (v w : Velocity) :
    load v w * (‖v-w‖^γ * ‖v-w‖) ≤
      bracket v ^ 4 * (16 * (‖v-w‖^γ * ‖v-w‖) + 4 * bracket w ^ 8) := by
  rw [show bracket v ^ 4 = (bracket v ^ 2)^2 by ring,bracket_sq,
    show bracket w ^ 8 = ((bracket w ^ 2)^2)^2 by ring,bracket_sq]
  by_cases h : ‖v-w‖ ≤ 1
  · have hw : ‖w‖ ≤ 1+‖v‖ := by
      calc
        _ = ‖v-(v-w)‖ := by rw [sub_sub_cancel]
        _ ≤ ‖v‖ + ‖v-w‖ := norm_sub_le _ _
        _ ≤ _ := by linarith
    have hl : load v w ≤ (1+‖v‖^2)^2 * 16 := by
      have hd : 2+‖v‖^2+‖w‖^2 ≤ (1+‖v‖^2)*4 := by
        nlinarith [norm_nonneg w,sq_nonneg (‖v‖ - 1)]
      unfold load
      exact (pow_le_pow_left₀ (by positivity) hd 2).trans_eq (by ring)
    rw [mul_add,← mul_assoc _ 16]
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right hl (by positivity)) (by positivity)
  · have he : ‖v-w‖^γ * ‖v-w‖ ≤ 1 := by
      rw [← rpow_add_one (lt_trans zero_lt_one (not_le.mp h)).ne']
      exact (rpow_le_rpow_of_exponent_le (le_of_not_ge h)
        (show γ + 1 ≤ 0 by linarith [hγ.2])).trans_eq (rpow_zero _)
    refine (mul_le_of_le_one_right (load_nn _ _) he).trans ?_
    rw [mul_add]
    refine le_add_of_nonneg_of_le (by positivity) ?_
    have hd : 2+‖v‖^2+‖w‖^2 ≤ (1+‖v‖^2)*(2*(1+‖w‖^2)^2) := by
      nlinarith [sq_nonneg (‖w‖^2),mul_nonneg (sq_nonneg ‖v‖) (sq_nonneg ‖w‖),
        mul_nonneg (sq_nonneg ‖v‖) (sq_nonneg (‖w‖^2))]
    exact (pow_le_pow_left₀ (by positivity) hd 2).trans_eq (by ring)

theorem weighted_slope (hf : LogSlice f c C a A L) (hi : information f ≤ I)
    (hm : Expected volume (Relaxation.weight 8 f) M) :
    Expected volume (Relaxation.weight 4 (slope f)) (M+I) := by
  have he : Expected volume (energyDensity (amplitude f)) (I/4) :=
    ⟨amplitude_energy_int hf, by unfold information at hi; linarith⟩
  have hc := slope_continuous hf
  refine ((hm.add (he.scale (show 0 ≤ (4:ℝ) by norm_num))).trans
    (show M+4*(I/4) ≤ M+I by linarith)).mono (by unfold Relaxation.weight; simp_rw [show ∀ v : Velocity, bracket v ^ 4 = (1+‖v‖^2)^2 from fun v => by rw [← bracket_sq]; ring]; fun_prop)
    (fun v => mul_nonneg (pow_nonneg (bracket_pos _).le _) (slope_nonneg f _)) ?_
  intro v
  have hd : HasFDerivAt f (f v • fderiv ℝ (logDensity f) v) v := by
    have hh := (hf.logControl.diff v).hasFDerivAt.exp
    have hh' : (fun v => exp (logDensity f v)) = f :=
      funext fun v => Real.exp_log (hf.density.pos v)
    rwa [hh',congrFun hh' v] at hh
  rw [Relaxation.weight,Temporal.slope,hd.fderiv,norm_smul,Real.norm_of_nonneg (hf.density.pos v).le,
    Relaxation.weight,amplitude_energy hf]
  have hv : bracket v ^ 4 * ‖fderiv ℝ (logDensity f) v‖ ≤
      bracket v ^ 8 + ‖fderiv ℝ (logDensity f) v‖^2 :=
    by nlinarith [sq_nonneg (‖fderiv ℝ (logDensity f) v‖ - bracket v ^ 4),
      sq_nonneg (bracket v ^ 4)]
  linarith only [mul_le_mul_of_nonneg_left hv (hf.density.pos v).le]

def fee (γ B I M : ℝ) := (16*Temporal.kernel γ B + 4*M)*(M+I)

theorem weighted_part (hf : LogSlice f c C a A L) (hγ : VerySoft γ)
    (hB : Expected volume (fun v => f v^3) B) (hi : information f ≤ I)
    (hm : Expected volume (Relaxation.weight 8 f) M) :
    Expected (volume.prod volume) (fun x : Pair => load x.1 x.2 * part γ f x)
      (fee γ B I M) := by
  have hn := slope_continuous hf
  have hc := hf.continuous
  have hk := Temporal.kernel_nonneg hf hγ hB
  have hM := (integral_nonneg (Relaxation.weight_nonneg hf.density _)).trans hm.le
  have hp (v w : Velocity) : 0 ≤ load v w * part γ f (v,w) := by
    have := slope_nonneg f v
    have := hf.density.pos w
    simp only [part]
    exact mul_nonneg (load_nn _ _) (by positivity)
  refine Temporal.joint (by unfold part load; fun_prop) (fun x => hp _ _)
    ((weighted_slope hf hi hm).scale (show 0 ≤ 16*Temporal.kernel γ B + 4*M by positivity))
    (ae_of_all _ fun v => ?_)
  rw [mul_comm]
  have hh := (((translated hf hγ hB v).scale (show 0 ≤ (16:ℝ) by norm_num)).add
    (hm.scale (show 0 ≤ (4:ℝ) by norm_num))).scale (show 0 ≤ Relaxation.weight 4 (slope f) v from
      mul_nonneg (pow_nonneg (bracket_pos _).le _) (slope_nonneg _ _))
  refine hh.mono (by unfold part load; fun_prop) (hp v) (fun w => ?_)
  simp only [Relaxation.weight,part]
  linarith only [mul_le_mul_of_nonneg_right (load_le hγ v w)
    (mul_nonneg (slope_nonneg f v) (hf.density.pos w).le)]

end FengWangKac.Boltzmann.Continuation.Viscosity.StrongLimit
