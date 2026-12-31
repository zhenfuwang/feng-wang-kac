import FengWangKac.BoltzmannHSUabLog

/-! # Radial comparison at the two endpoint exponents -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology InnerProductSpace

namespace FengWangKac.Boltzmann.Continuation.Viscosity.TimeScore
open Fisher Fisher.Temporal JointEntropyPair Sharp Sums Appendix LongTime
open Appendix.ClassicalUpgrade

variable {c C a A L B K M R U T t s d δ ε τ γ l D ν₀ κ η ρ θ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n m r k j : ℕ} {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {W W' : Rate} {V : Configuration n} {F G : Configuration n → ℝ}
variable {p : Pair} {x : Event} {Z : ℝ → ℝ}
variable {I J : ℝ} {X : Spin}
variable {y z q a₁ a₂ a₃ a₄ P E U₀ : ℝ}

def scaleRate (γ : ℝ) (m : ℕ) := γ + (power m - 1)

def scaleCost (γ B : ℝ) (m : ℕ) := Temporal.kernel (scaleRate γ m) B + Temporal.kernel (-2) B

theorem soft_scale (hγ : VerySoft γ) (hm : -2 - γ < power m) :
    VerySoft (scaleRate γ m) := by
  unfold scaleRate
  exact ⟨by linarith,by linarith [power_one m,hγ.2]⟩

theorem scale_compare (m : ℕ) (hκ : κ ∈ Icc γ (-2)) (hq : 0 ≤ q) :
    q ^ κ * q ^ (power m - 1) ≤ q ^ (scaleRate γ m) + q ^ (-2:ℝ) := by
  rcases hq.eq_or_lt with hq|hq
  · rw [← hq,Real.zero_rpow (show κ ≠ 0 by linarith [hκ.2]),zero_mul]
    exact add_nonneg (Real.rpow_nonneg le_rfl _) (Real.rpow_nonneg le_rfl _)
  rw [← Real.rpow_add hq]
  rcases le_total q 1 with h|h
  · exact (Real.rpow_le_rpow_of_exponent_ge hq h
      (show scaleRate γ m ≤ κ + (power m - 1) from add_le_add_right hκ.1 _)).trans
        (le_add_of_nonneg_right (by positivity))
  exact (Real.rpow_le_rpow_of_exponent_le h
    (show κ + (power m - 1) ≤ -2 by linarith [hκ.2,power_one m])).trans
      (le_add_of_nonneg_left (by positivity))

theorem scale_expected {H : Pair → ℝ} (hκ : κ ∈ Icc γ (-2)) (hH : Measurable H) (hn : ∀ p, 0 ≤ H p)
    (h₁ : Expected (radialPairs (scaleRate γ m)) H K)
    (h₂ : Expected (radialPairs (-2)) H M) :
    Expected (radialPairs κ) (fun p => speed p ^ (power m - 1) * H p) (K + M) := by
  rw [radial_expected] at *
  have hs := continuous_speed.measurable
  refine (h₁.add h₂).mono ((hs.pow_const _).mul ((hs.pow_const _).mul hH))
    (fun p => mul_nonneg (Real.rpow_nonneg (speed_nonneg _) _)
      (mul_nonneg (Real.rpow_nonneg (speed_nonneg _) _) (hn _))) (fun p => ?_)
  rw [← mul_assoc,← add_mul]
  exact mul_le_mul_of_nonneg_right (scale_compare m hκ (speed_nonneg _)) (hn _)

theorem scale_price (hf : LogSlice f c C a A L) (hγ : VerySoft γ)
    (hκ : κ ∈ Icc γ (-2)) (hm : -2 - γ < power m)
    (hB : Expected volume (fun v => f v^3) B) (hi : information f ≤ I)
    (hg : Measurable g) (hG : Expected volume (fun v => g v^2) 1) (s : ℝ) :
    Expected ((spinLaw κ).prod volume) (fun z => |z.1.1| ^ (power m - 1) * price f g s z)
      (scaleCost γ B m * (1 + I/2)) := by
  have hk := soft_scale hγ hm
  have h₂ : VerySoft (-2) := ⟨by norm_num,le_rfl⟩
  have hl : Fisher.Temporal.Dual.Control (fun v => g v ^ 2) 1 :=
    ⟨hg.pow_const _,fun _ => sq_nonneg _,hG⟩
  have h₁ := orbit_cost (scale_expected hκ
    (leg_measurable hl.meas hf.continuous.measurable) (leg_nonneg hl.nn hf.density)
    (leg_expected hf hk hB hl) (leg_expected hf h₂ hB hl)) 0
  have h₃ := orbit_cost (scale_expected hκ (action_measure hf) (action_nonneg hf.density)
    (action_expected hf hk hB hi) (action_expected hf h₂ hB hi)) s
  simp only [orbit_speed] at h₁ h₃
  simp only [price,mul_add]
  exact (h₁.add h₃).trans (by unfold scaleCost; linarith)

theorem scale_effort (hf : LogSlice f c C a A L) (hγ : VerySoft γ)
    (hκ : κ ∈ Icc γ (-2)) (hm : -2 - γ < power m)
    (hB : Expected volume (fun v => f v^3) B) (hi : information f ≤ I)
    (hg : Measurable g) (hG : Expected volume (fun v => g v^2) 1)
    (hn : ∀ v, 0 ≤ g v) (hs : 0 < s) :
    Expected ((spinLaw κ).prod volume)
      (fun z => |z.1.1| ^ (power m - 1) * angularEffort s f g z / s)
      (scaleCost γ B m * (1 + I/2)) := by
  let P (w : ℝ × Spin × Velocity) :=
    |w.2.1.1| ^ (power m - 1) * price f g w.1 w.2
  have hP : Measurable P :=
    (measurable_snd.fst.fst.abs.pow_const _).mul (price_joint hf hg)
  have hj := Temporal.interval (s := 0) (t := s) hP
    (fun z => mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (price_nonneg hf.density _ _ _))
    (fun r _ => scale_price hf hγ hκ hm hB hi hg hG r)
  rw [zero_sub,abs_neg,abs_of_pos hs] at hj
  have ha : Measurable (amplitude f) := (amplitude_c1 hf).continuous.measurable
  have hr : Measurable (rootPair f) :=
    (ha.comp measurable_fst).mul (ha.comp measurable_snd)
  have he (r : ℝ) : Measurable (fun z => rootPair f (orbit r z)) :=
    hr.comp (orbit_preserving γ r).measurable
  have hp : Measurable (fun z : Spin × Velocity => amplitude f (partner z.2 z.1)) := by
    simpa only [Function.comp_def,orbit_zero] using
      ha.comp ((orbit_preserving γ 0).measurable.snd)
  have hme : Measurable (angularEffort s f g) :=
    ((he s).sub (he 0)).abs.mul ((hg.comp measurable_snd).mul hp)
  refine ((hj.scale (show 0 ≤ s⁻¹ by positivity)).trans (by field_simp; exact le_rfl)).mono
    (((measurable_fst.fst.abs.pow_const _).mul hme).div_const _)
    (fun z => div_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (mul_nonneg (abs_nonneg _) (mul_nonneg (hn _) (root_nonneg _ _)))) hs.le) (fun z => ?_)
  simp only [P]
  rw [integral_const_mul,div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (arc_cost hf hn _ _) (Real.rpow_nonneg (abs_nonneg _) _)) (by positivity)

end FengWangKac.Boltzmann.Continuation.Viscosity.TimeScore
