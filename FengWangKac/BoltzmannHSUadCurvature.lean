import FengWangKac.BoltzmannHSUadInteraction

/-! # Second time derivative of the regularized entropy and its lower bound -/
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
variable {y z y₀ z₀ a₁ a₂ a₃ a₄ P E U₀ c₀ C₀ a₀ A₀ L₀ : ℝ}
variable {q h j₀ : Velocity → ℝ}



namespace Motion
variable (H : Motion b γ u g T δ K R)
include H

theorem slopeAt_meas (ht : t ∈ Ioo 0 T) : Measurable (slopeAt u g δ t) :=
  (H.meas' ht).log.add measurable_const

theorem quotient_bound (ht : t ∈ Ioo 0 T) (hs : s ∈ Ioo 0 T) (he : s ≠ t) (v : Velocity) :
    ‖_root_.slope (fun r => slopeAt u g δ r v) t s‖ ≤ K/δ := by
  have hh := (convex_Ioo (0:ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun _ hr => (H.slope_deriv hr v).hasDerivWithinAt)
    (fun _ hr => H.slope_bound hr v) ht hs
  rw [slope_def_field,norm_div,div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr he))]
  exact hh

theorem slope_contribution (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun s => entropyRate b γ u g δ s - pairing b γ u g δ t s)
      ((1-δ) * timeEnergy b γ u g δ t) t := by
  let F (s : ℝ) (v : Velocity) :=
    _root_.slope (fun r => slopeAt u g δ r v) t s * velocity b γ u s v
  let G (v : Velocity) := testSlope b γ u g δ t v * velocity b γ u t v
  have hh : Tendsto (fun s => ∫ v, F s v) (𝓝[≠] t) (𝓝 (∫ v, G v)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun v => (K/δ*K) * g v) ?_ ?_ (H.mass.integrable.const_mul _) ?_
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds ht)] with s hs
      simp only [F,slope_def_field]
      exact ((((H.slopeAt_meas hs).sub (H.slopeAt_meas ht)).div_const _).mul
        (H.velocity_meas hs)).aestronglyMeasurable
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds ht),
        self_mem_nhdsWithin] with s hs he
      filter_upwards with v
      have hK := H.bound
      have hδ := H.size.1
      unfold F
      rw [norm_mul,mul_assoc]
      exact mul_le_mul (H.quotient_bound ht hs he v) (H.speed s hs v)
        (norm_nonneg _) (by positivity)
    filter_upwards with v
    exact (hasDerivAt_iff_tendsto_slope.mp (H.slope_deriv ht v)).mul
      ((H.velocity_continuous ht v).tendsto.mono_left nhdsWithin_le_nhds)
  have hG : (∫ v, G v) = (1-δ) * timeEnergy b γ u g δ t := by
    rw [timeEnergy,rateSquare,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with v
    unfold G testSlope rateChange
    ring
  rw [hG] at hh
  refine hasDerivAt_iff_tendsto_slope.mpr (hh.congr' ?_)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds ht)] with s hs
  rw [slope_def_field,entropyRate,entropyRate,sub_self,sub_zero,pairing,pairing,
    ← integral_sub (H.pairing_int hs hs) (H.pairing_int ht hs),← integral_div]
  apply integral_congr_ae
  filter_upwards with v
  unfold F
  rw [slope_def_field]
  ring

theorem entropyRate_deriv (ht : t ∈ Ioo 0 T) :
    HasDerivAt (entropyRate b γ u g δ)
      ((1-δ) * timeEnergy b γ u g δ t + interaction b γ u g δ t) t := by
  refine ((H.slope_contribution ht).add (H.pairing_deriv ht)).congr_of_eventuallyEq ?_
  filter_upwards with s
  rw [Pi.add_apply,sub_add_cancel]

theorem entropyRate_lower (ht : t ∈ Ioo 0 T) :
    timeEnergy b γ u g δ t / 4 - (4*R^2+1) ≤
      (1-δ) * timeEnergy b γ u g δ t + interaction b γ u g δ t := by
  have hi := H.interaction_bound ht
  rw [Real.norm_eq_abs] at hi
  let E := timeEnergy b γ u g δ t
  have hp : 0 ≤ E := integral_nonneg (rate_nonneg (H.positive' ht) _)
  have h₁ := Real.sq_sqrt (show 0 ≤ 1+E by positivity)
  have h₂ := sq_nonneg (√(1+E) - 4*R)
  have h₃ := mul_le_mul_of_nonneg_right H.size.2 hp
  have h₄ := (neg_le_abs _).trans hi
  dsimp only [E] at h₁ h₂ h₃
  linarith only [h₁,h₂,h₃,h₄]

end Motion

end FengWangKac.Boltzmann.Continuation.Viscosity.TimeScore
