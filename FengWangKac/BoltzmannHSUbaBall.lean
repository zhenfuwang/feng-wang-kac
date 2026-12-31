import FengWangKac.BoltzmannHSUazValue
import FengWangKac.BoltzmannHSUazDirection
import FengWangKac.BoltzmannOutwardBall

/-! # Approximation by the positive kernel at Lebesgue points -/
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
variable {J : ℝ} {W' : Rate} {E : Event → ℝ}

open ParticleFI ParticleFI.Marginal KacFisherPropagation
variable {seq : ℕ → Velocity → ℝ} {ρ₀ : ℝ}
variable {U₀ : ∀ k, ℝ → Configuration k → ℝ} {r₁ : ℕ → ℝ}
variable {P₀ Q₀ : Configuration k → ℝ} {Y : ∀ k, Configuration k → ℝ}
variable {F₁ : ℕ → Configuration k → ℝ} {i j₁ : Fin k}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {Λ₀ : DeFinetti Y I} {σ : Direction}
variable {P₁ : Configuration (k+1) → ℝ} {i₁ : Fin (k+1)} {V : Configuration k}

variable {Φ₁ Φ₂ Q Z₁ : ℝ → ℝ} {p₀ : Polynomial ℝ}
variable {A₀ : Mixture b γ f I U₀}
variable {τ₀ a₀ a₁ q₀ q₁ r₂ r₃ : ℝ}
variable {a₀' a₁' q₀' q₁' : Velocity → ℝ} {V₁ : ℝ → Velocity → ℝ}
variable {χ : ℝ → ℝ → ℝ}
variable {A₁ : Velocity → ℝ}

open Fluctuation

variable {K₀ K₁ L₁ B₁ E₁ : ℝ}
variable {D₀ : Parameters γ κ n} {D₁ : ℕ → Parameters γ κ n}

open Metric

theorem Smoothing.slice_int (hg : Smoothing g K 1) (hi : Integrable f) (v : Velocity) :
    Integrable (fun w => g (v-w) * f w) :=
  hi.bdd_mul (hg.smooth.continuous.measurable.comp
    (measurable_const.sub measurable_id)).aestronglyMeasurable
    ⟨K,fun _ => (Real.norm_of_nonneg (hg.range _).1).le.trans (hg.range _).2⟩

theorem kernel_error (hi : Integrable f) (n : ℕ) (hd : 0 < δ) (v : Velocity) :
    |spread (kernel n δ) f v - f v| ≤
      scale n δ * ∫ w in closedBall v δ, ‖f w - f v‖ := by
  have hi' := (smoothing_kernel n hd).slice_int hi v
  have hj := ((kernel_int n hd).comp_sub_left v).mul_const (f v)
  have hk : IntegrableOn (fun w => ‖f w - f v‖) (closedBall v δ) :=
    (hi.integrableOn.sub (integrableOn_const measure_closedBall_lt_top.ne)).norm
  have he : (∫ w, kernel n δ (v-w) * f v) = f v := by
    rw [integral_mul_const,integral_sub_left_eq_self,kernel_mass n hd,one_mul]
  have he' : spread (kernel n δ) f v - f v =
      ∫ w, kernel n δ (v-w)*f w - kernel n δ (v-w)*f v := by
    rw [integral_sub hi' hj,he]
    rfl
  rw [he',← integral_indicator measurableSet_closedBall,← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono (hi'.sub' hj).abs
    ((hk.integrable_indicator measurableSet_closedBall).const_mul _) fun w => ?_)
  rw [← mul_sub,abs_mul,abs_of_nonneg (kernel_range n hd _).1]
  by_cases hw : w ∈ closedBall v δ
  · rw [indicator_of_mem hw,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (kernel_range n hd _).2 (abs_nonneg _)
  rw [indicator_of_notMem hw,mul_zero]
  rw [mem_closedBall,dist_comm,dist_eq_norm] at hw
  rw [kernel_zero n hd (le_of_not_ge hw),zero_mul]

theorem kernel_average (hi : Integrable f) (n : ℕ) (hd : 0 < δ) (v : Velocity) :
    |spread (kernel n δ) f v - f v| ≤
      (π*4/3 / area n) * (⨍ w in closedBall v δ, ‖f w - f v‖) := by
  refine (kernel_error hi n hd v).trans_eq ?_
  rw [setAverage_eq,smul_eq_mul,volume_velocity_ball v hd.le,scale]
  have hp := area_pos n
  field_simp

theorem spread_ae (hi : Integrable f) (n : ℕ) :
    ∀ᵐ v ∂volume, Tendsto (fun δ => spread (kernel n δ) f v) (𝓝[>] 0) (𝓝 (f v)) := by
  have hh := IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub volume hi.locallyIntegrable 0
  filter_upwards [hh] with v hv
  have ht := hv (fun _ => v) id (show Tendsto (id : ℝ → ℝ) (𝓝[>] 0) (𝓝[>] 0) from tendsto_id)
    (Eventually.of_forall fun _ => mem_closedBall_self (by simp))
  have hu := ht.const_mul (π*4/3 / area n)
  rw [mul_zero] at hu
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hu
  filter_upwards [self_mem_nhdsWithin] with δ hd
  rw [Real.dist_eq]
  exact kernel_average hi n hd v

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
