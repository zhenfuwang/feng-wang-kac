import FengWangKac.BoltzmannHSEcdPoint

/-! # Identification of the signed representative at Lebesgue points -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LocalMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}

variable {p q : Pair} {δ₀ R₀ C₀ C₁ κ₀ : ℝ}
open Fisher.LocalCap

variable {F₀ : Velocity → ℝ} {U : Frame}

open scoped NNReal
variable {Q Y₀ V₀ R₁ N₀ : ℝ → ℝ} {k₀ : ℝ≥0} {α₀ ρ₁ δ₁ ε₁ η₀ a₁ b₀ b₁ : ℝ}


namespace Interior


namespace Bootstrap

variable {j j₀ : Direction → ℝ}

open scoped Classical

namespace Flow

namespace Signal
theorem cone_error (hf : Signal f) (hr : 0 < r) (x : Velocity) :
    |sample (cone r) f x - area r * f x| ≤
      ∫ v in closedBall x r, ‖f v - f x‖ := by
  have he : area r * f x = ∫ v, cone r (v-x) * f x := by
    rw [integral_mul_const,integral_sub_right_eq_self,area]
  have hi := sample_int hf.integrable (probe_cone hr) x
  have hj := ((cone_integrable hr).comp_sub_right x).mul_const (f x)
  have hk : IntegrableOn (fun v => ‖f v - f x‖) (closedBall x r) :=
    (hf.integrable.integrableOn.sub (integrableOn_const measure_closedBall_lt_top.ne)).norm
  rw [he,sample,← integral_sub hi hj,← integral_indicator measurableSet_closedBall]
  refine abs_integral_le_integral_abs.trans
    (integral_mono (hi.sub hj).abs (hk.integrable_indicator measurableSet_closedBall)
      fun v => ?_)
  rw [← mul_sub,abs_mul,abs_of_nonneg (cone_mem hr _).1]
  by_cases hv : v ∈ closedBall x r
  · rw [indicator_of_mem hv,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (abs_nonneg _) (cone_mem hr _).2
  rw [indicator_of_notMem hv]
  rw [mem_closedBall,dist_eq_norm] at hv
  rw [cone_zero hr (le_of_not_ge hv),zero_mul]

theorem average_error (hf : Signal f) (hr : 0 < r) (x : Velocity) :
    |mean r f x - f x| ≤ 16 * (⨍ v in closedBall x r, ‖f v - f x‖) := by
  have ha := area_pos hr
  have hp := unitArea_pos
  rw [mean,show sample (cone r) f x / area r - f x =
    (sample (cone r) f x - area r * f x) / area r by rw [sub_div,mul_div_cancel_left₀ _ ha.ne'],
    abs_div,abs_of_pos ha]
  refine le_trans (div_le_div₀ (integral_nonneg fun v => norm_nonneg _)
    (cone_error hf hr x) (by positivity) (area_lower hr)) ?_
  rw [setAverage_eq,smul_eq_mul,volume_velocity_ball x hr.le]
  unfold unitArea
  exact le_of_eq (by field_simp)

theorem value_ae (hf : Signal f) : value f =ᵐ[volume] f := by
  have hh := IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub volume
    hf.integrable.locallyIntegrable 0
  filter_upwards [hh] with x hx
  have ht := hx (fun _ => x) id (show Tendsto (id : ℝ → ℝ) (𝓝[>] 0) (𝓝[>] 0) from tendsto_id)
    (Eventually.of_forall fun _ => mem_closedBall_self (by simp))
  have hu := ht.const_mul (16:ℝ)
  rw [mul_zero] at hu
  apply Tendsto.limUnder_eq
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hu
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [Real.dist_eq]
  exact average_error hf hr x

end Signal
end Flow
end Bootstrap
end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
