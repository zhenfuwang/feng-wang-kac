import FengWangKac.BoltzmannHSLkTime

/-! # Differentiating the damped moment on a stopped trajectory -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Uniform
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ}


def response (n : ℕ) (ρ s : ℝ) (b : Angular) (γ : ℝ) (f : Velocity → ℝ) :=
  (∫ v, growth n ρ s v * f v) + ∫ v, test n s v * softQ b γ f v

theorem growth_meas (n : ℕ) (ρ s : ℝ) : Measurable (growth n ρ s) := by
  have ht := test_meas n s
  have he : Continuous linearEnergy := by unfold linearEnergy; fun_prop
  unfold growth
  fun_prop

theorem growth_mean (hf : LogSlice f c C a A L) (hρ : 0 ≤ ρ)
    (hs : 0 ≤ s) (n : ℕ) :
    Expected volume (fun v => growth n ρ s v * f v) (2 * ρ * dissipation n s f) := by
  have h : Expected volume (stored n s f) (dissipation n s f) := ⟨stored_int hf hs n, le_rfl⟩
  refine (h.scale (show 0 ≤ 2 * ρ by positivity)).mono
    ((growth_meas n ρ s).mul hf.continuous.measurable)
    (fun v => mul_nonneg (growth_nonneg hρ hs n v) (hf.density.pos v).le) ?_
  exact fun v => (mul_le_mul_of_nonneg_right (growth_le hρ hs n v)
    (hf.density.pos v).le).trans_eq (mul_assoc _ _ _)

theorem operator_meas (hf : LogSlice f c C a A L) (n : ℕ) (s γ : ℝ) (b : Angular) :
    Measurable (fun v => test n s v * softQ b γ f v) :=
  (test_meas n s).mul ((measurable_angularProjection hf.continuous.measurable _).mul
    hf.continuous.measurable)

theorem operator_int (hf : LogSlice f c C a A L) (hb : b.Folded) (hγ : VerySoft γ)
    (hs : 0 ≤ s) (n : ℕ) :
    Integrable (fun v => test n s v * softQ b γ f v) := by
  refine (power_bell (n + 6) (half_pos (half_pos hf.bounds.decay))
    (fluxConstant L C a b)).mono'
      (operator_meas hf n s γ b).aestronglyMeasurable ?_
  filter_upwards with v
  rw [norm_mul]
  exact mul_le_mul (test_norm hs n v) (soft_majorant hf hb hγ v)
    (norm_nonneg _) (power_nonneg _ _)

theorem timed_derivative (hu : LogSolution b γ u τ c C a A L) (hb : b.Folded)
    (hγ : VerySoft γ) (hρ : 0 ≤ ρ) (hT : T ≤ τ) (ht : t ∈ Ioo 0 T) (n : ℕ) :
    HasDerivAt (timed n ρ T u) (response n ρ (remaining ρ T t) b γ (u t)) t := by
  have hm (r : ℝ) (hr : r ∈ Icc 0 T) := hu.slice r (Icc_subset_Icc_right hT hr)
  have hf := hm t (Ioo_subset_Icc_self ht)
  have hs := remaining_nonneg hρ ht.2.le
  have hi := ((power_bell (n + 6) hf.bounds.decay C).const_mul (2 * ρ)).add''
    (power_bell (n + 6) (half_pos (half_pos hf.bounds.decay)) (fluxConstant L C a b))
  obtain ⟨ε,hε,he⟩ := Metric.isOpen_iff.mp isOpen_Ioo t ht
  rw [response, ← integral_add (growth_mean hf hρ hs n).integrable (operator_int hf hb hγ hs n)]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun r v => test n (remaining ρ T r) v * u r v)
    (F' := fun r v => growth n ρ (remaining ρ T r) v * u r v +
        test n (remaining ρ T r) v * softQ b γ (u r) v)
    (μ := volume) hε ?_ (test_int hf hs n)
    (((growth_meas n ρ _).mul hf.continuous.measurable).add
      (operator_meas hf n _ γ b)).aestronglyMeasurable
    ?_ hi ?_).2
  · filter_upwards [Icc_mem_nhds ht.1 ht.2] with r hr
    exact (test_int (hm r hr) (remaining_nonneg hρ hr.2) n).aestronglyMeasurable
  · filter_upwards with v r hr
    have hr' := Ioo_subset_Icc_self (he hr)
    have hg := hm r hr'
    have hr₀ := remaining_nonneg hρ hr'.2
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, Real.norm_of_nonneg (hg.density.pos v).le]
      exact (mul_le_mul (growth_bound hρ hr₀ n v) (hg.bounds.upper v)
        (hg.density.pos v).le (mul_nonneg (by positivity) (power_nonneg _ _))).trans_eq
        (mul_assoc _ _ _)
    rw [norm_mul]
    exact mul_le_mul (test_norm hr₀ n v) (soft_majorant hg hb hγ v)
      (norm_nonneg _) (power_nonneg _ _)
  filter_upwards with v r hr
  exact (test_derivative hρ (he hr).2.le n v).fun_mul
    (slice_derivative hu hb hγ v ⟨(he hr).1, (he hr).2.trans_le hT⟩)

end Continuation.Uniform
end FengWangKac.Boltzmann
