import FengWangKac.BoltzmannHSUakHardy

/-! # Inverse-square bounds for the reference and the conditional law -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology InnerProductSpace ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
open Fisher Fisher.Temporal JointEntropyPair Sharp Sums Appendix LongTime
open Appendix.ClassicalUpgrade

variable {c C a A L B K M R U T t s d δ ε τ γ l D ν₀ κ η ρ θ Λ H I : ℝ}
variable {f g h ψ ϕ : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n m r k j : ℕ} {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {W : Rate} {α q x y z F G r₀ : ℝ}
variable {X : Spin} {P : Spin × Velocity → ℝ} {p : Pair} {e : Event}
variable {Z Φ : ℝ → ℝ}

def inverse (v : Velocity) := (‖v‖^2)⁻¹

theorem inverse_nn (v : Velocity) : 0 ≤ inverse v := by unfold inverse; positivity

theorem inverse_meas : Measurable inverse := by unfold inverse; fun_prop

def InverseBound (f : Velocity → ℝ) (K : ℝ) :=
  ∀ w, Expected volume (fun v => inverse (v-w)*f v) K

theorem inverse_of_slice (hf : LogSlice f c C a A L) (hi : information f ≤ H) :
    InverseBound f H := FluxSpace.hardy hf hi

theorem inverse_of_limit (h : S.Limit φ u) (ht : 0 ≤ t) :
    InverseBound (u t) (information f) := by
  intro w
  refine expected_limit (V := fun n v => inverse (v-w) * S.path (φ n) t v) ?_ ?_ ?_
  · intro n
    obtain ⟨_,_,_,_,_,hf⟩ := S.slice (φ n) ht
    exact inverse_of_slice hf (S.information _ ht) w
  · exact fun _ _ => mul_nonneg (inverse_nn _) ((S.positive _ ht).pos _).le
  filter_upwards [h.pointwise t ht] with v hv
  exact hv.const_mul _

theorem speed_shift (hγ : VerySoft γ) (v : Velocity) :
    ‖v‖ ^ γ * ‖v‖ ≤ 1 + inverse v := by
  rcases (norm_nonneg v).eq_or_lt with h|h
  · rw [← h,mul_zero]
    exact add_nonneg zero_le_one (inverse_nn _)
  have he : ‖v‖ ^ γ * ‖v‖ = ‖v‖ ^ (γ+1) := by rw [Real.rpow_add h,Real.rpow_one]
  rw [he]
  rcases le_total ‖v‖ 1 with hv|hv
  · refine le_add_of_nonneg_of_le zero_le_one ?_
    exact (Real.rpow_le_rpow_of_exponent_ge h hv
      (show (-2:ℝ) ≤ γ+1 by linarith [hγ.1])).trans_eq
        (by rw [Real.rpow_neg h.le,Real.rpow_two,inverse])
  exact (Real.rpow_le_one_of_one_le_of_nonpos hv
    (by linarith [hγ.2])).trans (le_add_of_nonneg_right (inverse_nn _))

theorem inverse_kinetic (hf : LogSlice f c C a A L) (hγ : VerySoft γ)
    (hi : information f ≤ H) (v : Velocity) :
    Expected volume (fun w => speed (v,w)^γ * speed (v,w)*f w) (1+H) := by
  have h₀ : Expected volume f 1 := ⟨hf.density.integrable,hf.density.mass.le⟩
  have h₁ := inverse_of_slice hf hi v
  have hn := hf.continuous
  refine (h₀.add h₁).mono (by unfold speed relative; fun_prop)
    (fun w => mul_nonneg (mul_nonneg (Real.rpow_nonneg (speed_nonneg _) _) (speed_nonneg _))
      (hf.density.pos w).le) (fun w => ?_)
  rw [show speed (v,w) = speed (w,v) from speed_swap (w,v)]
  simpa only [add_mul,one_mul] using
    mul_le_mul_of_nonneg_right (speed_shift hγ (w-v)) (hf.density.pos w).le

open TimeScore

theorem energy_leg (hf : LogSlice f c C a A L) (hγ : VerySoft γ)
    (hi : information f ≤ H) :
    Expected (radialPairs γ) (TimeScore.leg (energyDensity (amplitude f)) f) ((1+H)*(H/4)) := by
  rw [radial_expected,Measure.volume_eq_prod]
  have hg := energy_control hf hi
  have hH := hg.nonneg
  refine Temporal.joint ((continuous_speed.measurable.pow_const _).mul
    (leg_measurable hg.meas hf.continuous.measurable)) (fun p =>
      mul_nonneg (Real.rpow_nonneg (speed_nonneg _) _) (leg_nonneg hg.nn hf.density p))
    (hg.avg.scale (by linarith)) (ae_of_all _ fun v => ?_)
  rw [mul_comm]
  have he := (inverse_kinetic hf hγ hi v).scale (hg.nn v)
  convert he using 1
  funext w
  simp only [TimeScore.leg]
  ring

theorem action_control (hf : LogSlice f c C a A L) (hγ : VerySoft γ)
    (hi : information f ≤ H) (hH : 1 ≤ H) :
    Expected (radialPairs γ) (actionDensity f) (H^2) := by
  have hh := energy_leg hf hγ hi
  rw [radial_expected,Measure.volume_eq_prod] at hh ⊢
  have hv := hh.add (Temporal.reverse hh)
  simp only [actionDensity,mul_add]
  simp only [speed_swap] at hv
  exact hv.trans (by nlinarith)

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
