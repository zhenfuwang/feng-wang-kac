import FengWangKac.BoltzmannContinuationProduction

/-! # Time differentiation of all even velocity moments -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w z : Velocity}
variable {P : Velocity →L[ℝ] Velocity →L[ℝ] ℝ}
variable {ι : Type*} {b : Angular} {β : ℝ → ℝ}
variable {u q : ℝ → Velocity → ℝ} {h : Velocity → ℝ}
variable {x y p : Velocity} {L' C' A' a' c' K' α θ Λ U : ℝ}
variable {seq seq' : ℕ → Velocity → ℝ} {H : ℝ → ℝ} {times : ℕ → ℝ}
variable {n k j : ℕ} {p₀ p₁ p₂ : Pair} {σ : Direction} {W : Rate} {e : Direction}
variable {X Y x₀ x₁ x₂ y₀ y₁ y₂ z₀ z₁ s₀ s₁ m q₀ a₀ b₀ d₀ : ℝ} {x₃ : Spin}
variable {F G : Pair → ℝ} {H₀ : Event → ℝ} {S : Set Velocity} {μ : Measure Velocity}

theorem moment_derivative (hn : 0 < n) (hu : LogSolution b γ u T c C a A L) (hb : b.Folded)
    (hγ : VerySoft γ) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun s => moment (2*n) (u s)) (rate b γ n (u t)) t := by
  have hf := hu.slice t (Ioo_subset_Icc_self ht)
  have hm := hf.continuous.measurable
  have hi := power_bell n (half_pos (half_pos hf.bounds.decay)) (fluxConstant L C a b)
  obtain ⟨ε,hε,he⟩ := Metric.isOpen_iff.mp isOpen_Ioo t ht
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun r v => power n v * u r v) (F' := fun r v => power n v * softQ b γ (u r) v)
    (μ := volume) hε ?_ (weight_int hf (by omega : 0 < 2*n))
    ((power_continuous n).measurable.mul ((measurable_angularProjection hm _).mul hm)).aestronglyMeasurable
    ?_ hi ?_).2
  · filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
    exact (weight_int (hu.slice s hs) (by omega : 0 < 2*n)).aestronglyMeasurable
  · filter_upwards with v s hs
    rw [norm_mul,Real.norm_of_nonneg (power_nonneg n _)]
    exact mul_le_mul_of_nonneg_left
      (soft_majorant (hu.slice s (Ioo_subset_Icc_self (he hs))) hb hγ v) (power_nonneg n _)
  filter_upwards with v s hs
  exact (slice_derivative hu hb hγ v (he hs)).const_mul _

theorem moment_continuous (hn : 0 < n) (hu : LogSolution b γ u T c C a A L) :
    ContinuousOn (fun t => moment (2*n) (u t)) (Icc 0 T) := by
  refine continuousOn_of_dominated (F := fun t v => power n v * u t v)
    (fun t ht => (weight_int (hu.slice t ht) (by omega : 0 < 2*n)).aestronglyMeasurable)
    ?_ (power_bell n hu.initial.bounds.decay C)
    (ae_of_all _ fun v => continuousOn_const.mul (hu.continuous_time v))
  intro t ht
  have hf := hu.slice t ht
  filter_upwards with v
  rw [norm_mul,Real.norm_of_nonneg (power_nonneg n _),Real.norm_of_nonneg (hf.density.pos v).le]
  exact mul_le_mul_of_nonneg_left (hf.bounds.upper v) (power_nonneg n _)

end Continuation

end FengWangKac.Boltzmann
