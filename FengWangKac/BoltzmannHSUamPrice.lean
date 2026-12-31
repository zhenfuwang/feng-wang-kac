import FengWangKac.BoltzmannHSUamLow

/-! # The angular effort when the incoming relative speed exceeds the smoothing scale -/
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

def indicator (δ : ℝ) (z : Spin × Velocity) := remote δ (relative (orbit 0 z))

theorem indicator_meas (δ : ℝ) : Measurable (indicator δ) :=
  (remote_meas _).comp ((show Measurable relative by unfold relative; fun_prop).comp
    (orbit_preserving 0 0).measurable)

theorem indicator_nn (δ : ℝ) (z : Spin × Velocity) : 0 ≤ indicator δ z := remote_nn _ _

theorem Low.price (ha : Low ψ h δ K) (hf : LogSlice h c C a A L)
    (hγ : VerySoft γ) (hi : information h ≤ H) (hH : 1 ≤ H) (s : ℝ) :
    Expected ((spinLaw γ).prod volume)
      (fun z => indicator δ z * TimeScore.price h (rootTest H ψ h) s z) (H^2*(2+K)) := by
  have h₁ := orbit_cost (ha.leg hf hγ H) 0
  have h₂ := orbit_cost (action_control hf hγ hi hH) s
  have hm (s : ℝ) : Measurable (TimeScore.price h (rootTest H ψ h) s) :=
    ((leg_measurable ((ha.test_meas hf H).pow_const 2) hf.continuous.measurable).comp
      (orbit_preserving γ 0).measurable).add
        ((action_measure hf).comp (orbit_preserving γ s).measurable)
  refine ((h₁.add h₂).trans (show _ ≤ H^2*(2+K) from le_of_eq (by ring))).mono
    ((indicator_meas _).mul (hm s)) (fun z => mul_nonneg (indicator_nn _ _)
      (TimeScore.price_nonneg hf.density _ _ _)) (fun z => ?_)
  rw [TimeScore.price,mul_add]
  exact add_le_add le_rfl (mul_le_of_le_one_left (action_nonneg hf.density _)
    (remote_le _ _))

theorem effort_measurable (hf : LogSlice h c C a A L) (hm : Measurable g) (s : ℝ) :
    Measurable (angularEffort s h g) := by
  have ha : Measurable (amplitude h) := (amplitude_c1 hf).continuous.measurable
  have hr : Measurable (rootPair h) :=
    (ha.comp measurable_fst).mul (ha.comp measurable_snd)
  have he (r : ℝ) : Measurable (fun z => rootPair h (orbit r z)) :=
    hr.comp (orbit_preserving 0 r).measurable
  have hp : Measurable (fun z : Spin × Velocity => amplitude h (partner z.2 z.1)) := by
    simpa only [Function.comp_def,orbit_zero] using
      ha.comp ((orbit_preserving 0 0).measurable.snd)
  exact ((he s).sub (he 0)).abs.mul ((hm.comp measurable_snd).mul hp)

theorem Low.effort (ha : Low ψ h δ K) (hf : LogSlice h c C a A L)
    (hγ : VerySoft γ) (hi : information h ≤ H) (hH : 1 ≤ H) (s : ℝ) :
    Expected ((spinLaw γ).prod volume)
      (fun z => indicator δ z * angularEffort s h (rootTest H ψ h) z)
      (H^2*(2+K)*|s|) := by
  let g := rootTest H ψ h
  let Q (x : ℝ × Spin × Velocity) := indicator δ x.2 * TimeScore.price h g x.1 x.2
  have hq : Measurable Q :=
    ((indicator_meas _).comp measurable_snd).mul (TimeScore.price_joint hf (ha.test_meas hf H))
  have hj := Temporal.interval (s := 0) (t := s) hq
    (fun z => mul_nonneg (indicator_nn _ _) (TimeScore.price_nonneg hf.density _ _ _))
    (fun r _ => ha.price hf hγ hi hH r)
  rw [zero_sub,abs_neg] at hj
  refine hj.mono ((indicator_meas _).mul (effort_measurable hf (ha.test_meas hf H) s))
    (fun z => mul_nonneg (indicator_nn _ _) (mul_nonneg (abs_nonneg _)
      (mul_nonneg (ha.test_nn hH _) (root_nonneg _ _)))) (fun z => ?_)
  simp only [Q]
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (arc_cost hf (ha.test_nn hH) z s) (indicator_nn _ _)

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
