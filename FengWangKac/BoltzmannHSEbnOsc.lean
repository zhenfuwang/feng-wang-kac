import FengWangKac.BoltzmannHSEbmInterior

/-! # Oscillation of cone averages near a Hölder datum -/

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
theorem area_upper (hr : 0 < r) : area r ≤ (π*4/3)*r^3 := by
  have hi : IntegrableOn (fun _ => (1:ℝ)) (closedBall (0:Velocity) r) :=
    integrableOn_const measure_closedBall_lt_top.ne
  refine (integral_mono (cone_integrable hr)
    (hi.integrable_indicator measurableSet_closedBall) fun v => ?_).trans_eq ?_
  · by_cases hv : v ∈ closedBall (0:Velocity) r
    · rw [indicator_of_mem hv]
      exact (cone_mem hr v).2
    rw [indicator_of_notMem hv]
    rw [mem_closedBall,dist_zero_right] at hv
    exact (cone_zero hr (le_of_not_ge hv)).le
  rw [integral_indicator measurableSet_closedBall,setIntegral_const,smul_eq_mul,
    volume_velocity_ball _ hr.le,mul_one]

theorem sample_const (hf : Density f) (hg : Controlled (value f) (X+4) M δ)
    (hM : 0 ≤ M) (hδ : 0 ≤ δ) (hr : 0 < r) (hx : ‖x‖ ≤ X)
    (hy : ‖x-y‖+r ≤ R) (hR : R ≤ 4) :
    |sample (cone r) f y - area r * value f x| ≤ area r * (M * R^δ) := by
  have hi := (cone_integrable hr).comp_sub_right y
  have hR' : 0 ≤ R := by linarith [norm_nonneg (x-y)]
  have he : area r = ∫ v, cone r (v-y) := (integral_sub_right_eq_self (cone r) y).symm
  simp only [sample,he,← integral_mul_const]
  rw [← integral_sub ((probe_cone hr).int hf _) (hi.mul_const _)]
  refine (abs_integral_le_integral_abs).trans
    (integral_mono_ae (((probe_cone hr).int hf _).sub (hi.mul_const _)).abs
      (hi.mul_const _) ?_)
  filter_upwards [value_ae hf] with v hv
  rw [← mul_sub,abs_mul,abs_of_nonneg (cone_mem hr _).1,← hv]
  rcases le_total r ‖v-y‖ with hw|hw
  · simp [cone_zero hr hw]
  have h₀ := (norm_sub_le_norm_sub_add_norm_sub v y x).trans
    (by rw [norm_sub_rev y x]; linarith : ‖v-y‖+‖y-x‖ ≤ R)
  have h₁ : ‖v‖ ≤ X + 4 := by linarith [norm_sub_norm_le v x]
  exact mul_le_mul_of_nonneg_left ((hg.2 _ h₁ _ (by linarith)).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) h₀ hδ) hM))
      (cone_mem hr _).1

theorem smoothed_gap (hf : Density f) (hr : 0 < r) (x : Velocity) (t : ℝ) :
    smoothed (gap r h) f x t = smoothed (cone r) f x t - smoothed (cone r) f (x+h) t := by
  unfold smoothed
  rw [← integral_sub (smooth_int hf (probe_cone hr) _ _) (smooth_int hf (probe_cone hr) _ _)]
  apply integral_congr_ae
  filter_upwards with z
  rw [← mul_sub,sample,sample,sample,
    ← integral_sub ((probe_cone hr).int hf _) ((probe_cone hr).int hf _)]
  congr 1
  apply integral_congr_ae
  filter_upwards with v
  rw [gap,sub_mul,show v-(x-t • z)-h = v-(x+h-t • z) by abel]

end Bootstrap
end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
