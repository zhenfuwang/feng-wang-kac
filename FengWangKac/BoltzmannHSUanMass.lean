import FengWangKac.BoltzmannHSUanExchange

/-! # Uniformly small shell mass near the test location -/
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

open Metric

def close (δ : ℝ) (v : Velocity) := if ‖v‖ < δ then (1:ℝ) else 0

theorem close_nn (δ : ℝ) (v : Velocity) : 0 ≤ close δ v := by
  unfold close
  split <;> norm_num

theorem close_meas (δ : ℝ) : Measurable (close δ) :=
  Measurable.ite (measurableSet_lt measurable_norm measurable_const)
    measurable_const measurable_const

theorem shell_spread_le (hh : Density h) (hd : 0 < δ)
    (hn : 3 ≤ ε * ((n:ℝ)+1)) (hu : δ ≤ 1) (y : Velocity) :
    spread (shell n δ) h y ≤ δ^(-ε)*spread (kernel (n+1) δ) h y + (area (n+1))⁻¹ := by
  have h₀ := (smoothing_shell n hd).spread_bound hh y
  have h₁ := (smoothing_kernel (n+1) hd).spread_bound hh y
  have hi := (h₁.integrable.const_mul (δ^(-ε))).add'' (hh.integrable.const_mul (area (n+1))⁻¹)
  refine (integral_mono h₀.integrable hi fun v => ?_).trans_eq ?_
  · rw [← mul_assoc,← add_mul]
    exact mul_le_mul_of_nonneg_right (shell_majorant n hd hn hu _) (hh.nonneg v)
  rw [integral_add (h₁.integrable.const_mul _) (hh.integrable.const_mul _),
    integral_const_mul,integral_const_mul,hh.mass,mul_one]
  rfl

def smallVolume := 8 * volume.real (ball (0:Velocity) 1)

theorem smallVolume_nn : 0 ≤ smallVolume := by
  unfold smallVolume
  exact mul_nonneg (by norm_num) measureReal_nonneg

theorem ball_control (hd : 0 < δ) (w : Velocity) :
    Expected volume (fun v => close (2*δ) (v-w)) (smallVolume*δ^3) := by
  have he : (fun v => close (2*δ) (v-w)) = (ball w (2*δ)).indicator (fun _ => (1:ℝ)) := by
    funext v
    simp only [close,Set.indicator,Metric.mem_ball,dist_eq_norm]
  rw [he]
  refine ⟨(integrable_indicator_iff measurableSet_ball).mpr
    (integrableOn_const measure_ball_lt_top.ne),?_⟩
  rw [integral_indicator measurableSet_ball,setIntegral_const,smul_eq_mul,mul_one,
    measureReal_def,Measure.addHaar_ball_of_pos _ _ (by positivity : 0 < 2*δ),
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),smallVolume]
  simp only [Velocity,finrank_euclideanSpace_fin,measureReal_def]
  exact le_of_eq (by ring)

def localPrice (n : ℕ) (M : ℝ) := (M + (area (n+1))⁻¹) * smallVolume

theorem localPrice_nn (n : ℕ) (hM : 0 ≤ M) : 0 ≤ localPrice n M :=
  mul_nonneg (add_nonneg hM (inv_nonneg.mpr (area_pos _).le)) smallVolume_nn

theorem near_condition (hh : Density h) (ha : UnitTest ϕ)
    (hd : 0 < δ) (hu : δ ≤ 1) (he : 0 < ε) (hn : 3 ≤ ε * ((n:ℝ)+1))
    (hM : 0 ≤ M) (hm : ∀ y, ϕ y * spread (kernel (n+1) δ) h y ≤ M) (w : Velocity) :
    Expected volume (fun v => close δ (v-w) * (pull (shell n δ) ϕ v * h v))
      (localPrice n M * (δ^(-ε)*δ^3)) := by
  have hg := smoothing_shell n hd
  let U (y : Velocity) := close (2*δ) (y-w)
  have hu₀ : Measurable U := (close_meas _).comp (measurable_id.sub measurable_const)
  have hu₁ (y) : 0 ≤ U y := close_nn _ _
  refine hg.exchange ha hh ((close_meas _).comp (measurable_id.sub measurable_const))
    (fun _ => close_nn _ _) hu₁ ?_ ?_
  · filter_upwards with y
    intro v
    rcases lt_or_ge ‖y-v‖ δ with h'|h'
    · by_cases h'' : ‖v-w‖ < δ
      · have hy : ‖y-w‖ < 2*δ := by linarith [norm_sub_le_norm_sub_add_norm_sub y v w]
        simp only [close,U,h'',hy,if_true,le_refl]
      simp only [close,h'',if_false,zero_mul]
      exact mul_nonneg (hu₁ _) (hg.range _).1
    rw [shell_zero _ hd h',mul_zero,mul_zero]
  have h₀ : 1 ≤ δ^(-ε) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hd hu (by linarith)
  have h₁ := (area_pos (n+1)).le
  have hp (y) : ϕ y * spread (shell n δ) h y ≤ δ^(-ε)*(M+(area (n+1))⁻¹) := by
    refine (mul_le_mul_of_nonneg_left (shell_spread_le hh hd hn hu y) (ha.range y).1).trans ?_
    have hh' : ϕ y ≤ δ^(-ε) := (ha.range _).2.trans h₀
    linarith only [mul_le_mul_of_nonneg_left (hm y) (Real.rpow_nonneg hd.le (-ε)),
      mul_le_mul_of_nonneg_right hh' (inv_nonneg.mpr h₁)]
  have ht := (ball_control hd w).scale
    (by positivity : 0 ≤ δ^(-ε)*(M+(area (n+1))⁻¹))
  refine (ht.trans (show _ ≤ localPrice n M * (δ^(-ε)*δ^3) from
    le_of_eq (by rw [localPrice]; ring))).mono
      (hu₀.mul (ha.meas.mul (hg.spread_meas hh.measurable)))
      (fun y => mul_nonneg (hu₁ _) (mul_nonneg (ha.range _).1 (hg.spread_range hh _).1))
      (fun y => (mul_le_mul_of_nonneg_left (hp y) (hu₁ _)).trans_eq (mul_comm _ _))

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
