import FengWangKac.BoltzmannHSUamHardy

/-! # A low-density test and its integrated angular price -/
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

open TimeScore

def remote (δ : ℝ) (v : Velocity) := if δ ≤ ‖v‖ then (1:ℝ) else 0

theorem remote_nn (δ : ℝ) (v : Velocity) : 0 ≤ remote δ v := by
  unfold remote
  split <;> norm_num

theorem remote_le (δ : ℝ) (v : Velocity) : remote δ v ≤ 1 := by
  unfold remote
  split <;> norm_num

theorem remote_meas (δ : ℝ) : Measurable (remote δ) :=
  Measurable.ite (measurableSet_le measurable_const measurable_norm)
    measurable_const measurable_const

structure Low (ψ h : Velocity → ℝ) (δ K : ℝ) : Prop where
  meas : Measurable ψ
  range : ∀ v, ψ v ∈ Icc (0:ℝ) 1
  far : ∀ w, Expected volume (fun v =>
    remote δ (v-w)*inverse (v-w)*(ψ v*h v)) K

def rootTest (H : ℝ) (ψ h : Velocity → ℝ) (v : Velocity) := H * ψ v * amplitude h v

theorem Low.test_meas (ha : Low ψ h δ K) (hf : LogSlice h c C a A L) (H : ℝ) :
    Measurable (rootTest H ψ h) :=
  (measurable_const.mul ha.meas).mul (amplitude_c1 hf).continuous.measurable

theorem Low.test_nn (ha : Low ψ h δ K) (hH : 1 ≤ H) (v : Velocity) :
    0 ≤ rootTest H ψ h v :=
  mul_nonneg (mul_nonneg (zero_le_one.trans hH) (ha.range v).1) (root_nonneg _ _)

theorem Low.response (ha : Low ψ h δ K) (hf : LogSlice h c C a A L)
    (hγ : VerySoft γ) (H : ℝ) (w : Velocity) :
    Expected volume (fun v => remote δ (v-w) * speed (v,w) ^ γ *
      (speed (v,w) * (rootTest H ψ h v)^2)) (H^2*(1+K)) := by
  have h₀ : Expected volume h 1 := ⟨hf.density.integrable,hf.density.mass.le⟩
  have h₁ := (h₀.add (ha.far w)).scale (sq_nonneg H)
  have hs := continuous_speed.measurable.comp
    (show Measurable (fun v : Velocity => (v,w)) from measurable_prodMk_right)
  have hu := (remote_meas δ).comp (show Measurable (fun v : Velocity => v-w) by fun_prop)
  refine h₁.mono ((hu.mul (hs.pow_const _)).mul (hs.mul ((ha.test_meas hf H).pow_const _)))
    (fun v => mul_nonneg (mul_nonneg (remote_nn _ _) (Real.rpow_nonneg (speed_nonneg _) _))
      (mul_nonneg (speed_nonneg _) (sq_nonneg _))) (fun v => ?_)
  have hv := (hf.density.pos v).le
  have hp := (ha.range v).1
  have hq := (ha.range v).2
  have he : remote δ (v-w) * (speed (v,w)^γ * speed (v,w)) * (ψ v^2*h v)
      ≤ h v + remote δ (v-w)*inverse (v-w)*(ψ v*h v) := by
    have hm : ψ v ^ 2 ≤ ψ v := by nlinarith
    have hr := remote_nn δ (v-w)
    have hh := mul_le_mul_of_nonneg_left (speed_shift hγ (v-w)) hr
    have hj := mul_le_mul hh (mul_le_mul_of_nonneg_right hm hv) (by positivity)
      (mul_nonneg hr (add_nonneg zero_le_one (inverse_nn _)))
    have ht : remote δ (v-w) * ψ v ≤ 1 :=
      (mul_le_mul (remote_le _ _) hq hp zero_le_one).trans_eq (one_mul _)
    exact hj.trans (by linarith only [mul_le_mul_of_nonneg_right ht hv])
  simp only [rootTest,mul_pow,root_sq hf.density]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left he (sq_nonneg H))

theorem Low.leg (ha : Low ψ h δ K) (hf : LogSlice h c C a A L)
    (hγ : VerySoft γ) (H : ℝ) :
    Expected (radialPairs γ) (fun p => remote δ (relative p) *
      TimeScore.leg (fun v => (rootTest H ψ h v)^2) h p)
      (H^2*(1+K)) := by
  let Q (p : Pair) := speed p ^ γ * (remote δ (relative p) *
      TimeScore.leg (fun v => (rootTest H ψ h v)^2) h p)
  have hm : Measurable Q := (continuous_speed.measurable.pow_const _).mul
    (((remote_meas _).comp (by unfold relative; fun_prop : Measurable relative)).mul
      (leg_measurable ((ha.test_meas hf H).pow_const 2) hf.continuous.measurable))
  have hn (p : Pair) : 0 ≤ Q p :=
    mul_nonneg (Real.rpow_nonneg (speed_nonneg _) _)
      (mul_nonneg (remote_nn _ _) (leg_nonneg (fun _ => sq_nonneg _) hf.density _))
  have hp : 0 ≤ H^2*(1+K) := by
    have hK := (integral_nonneg (μ := volume) (fun v => mul_nonneg
      (mul_nonneg (remote_nn δ (v-0)) (inverse_nn _))
      (mul_nonneg (ha.range v).1 (hf.density.pos _).le))).trans (ha.far 0).le
    positivity
  have hh : Expected (volume.prod volume) (fun p : Pair => Q p.swap) (H^2*(1+K)) := by
    have hj : Expected volume (fun w => H^2*(1+K)*h w) (H^2*(1+K)) :=
      ⟨hf.density.integrable.const_mul _,by rw [integral_const_mul,hf.density.mass,mul_one]⟩
    refine Temporal.joint (hm.comp measurable_swap) (fun p => hn _) hj
      (ae_of_all _ fun w => ?_)
    rw [mul_comm]
    convert (ha.response hf hγ H w).scale (hf.density.pos w).le using 1
    funext v
    simp only [Q,TimeScore.leg,Prod.swap_prod_mk,relative]
    ring
  rw [radial_expected,Measure.volume_eq_prod]
  exact Temporal.reverse hh

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
