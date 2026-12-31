import FengWangKac.BoltzmannHSUtOrbit
import FengWangKac.BoltzmannHSLrTime

/-! # Continuity in total variation of the collision increments -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity.StrongLimit
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P N G Z V σ d₀ p q τ₀ η₀ : ℝ}
variable {t Λ I : ℝ} {X₀ : Spin}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
open Fisher Fisher.Temporal
theorem total_meas (γ : ℝ) (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun s => total γ s f g) :=
  ((deviation_meas hf hg).stronglyMeasurable.integral_prod_right'
    (ν := (spinLaw γ).prod volume)).measurable

theorem total_bound (h : S.Limit φ u) (ht : 0 ≤ t) (hr : 0 ≤ r) (s : ℝ) :
    ‖total γ s (u t) (u r)‖ ≤
      4 * Temporal.cost γ (cubicCap f) (information f) * |s| := by
  rw [Real.norm_of_nonneg (total_nn _ _ _ _)]
  have hh := ((h.orbit_variation ht s).add (h.orbit_variation hr s))
  have hi := deviation_expected S.soft (h.density t ht) (h.density r hr) (h.cubic ht)
    (h.cubic hr) zero_lt_one s
  exact (integral_mono hi.integrable hh.integrable (fun z => abs_sub _ _)).trans
    (hh.le.trans_eq (by ring))

theorem angular_zero (h : S.Limit φ u) (ht : 0 ≤ t) :
    Tendsto (fun r => ∫ s, total γ s (u t) (u r) ∂angleMeasure b)
      (𝓝[Ici 0] t) (𝓝 0) := by
  conv_rhs => rw [← integral_zero (α := ℝ) (μ := angleMeasure b) (G := ℝ)]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun s => 4 * Temporal.cost γ (cubicCap f) (information f) * |s|)
    ?_ ?_ (S.base.first.abs.const_mul _) (ae_of_all _ fun s => total_tendsto h ht s)
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact (total_meas γ (h.density t ht).measurable
      (h.density r hr).measurable).aestronglyMeasurable
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact ae_of_all _ (total_bound h ht hr)

def gap (b : Angular) (γ : ℝ) (f g : Velocity → ℝ) :=
  ∫ x, |difference f x - difference g x| ∂(full b γ).law

theorem gap_nn (b : Angular) (γ : ℝ) (f g : Velocity → ℝ) : 0 ≤ gap b γ f g :=
  integral_nonneg fun _ => abs_nonneg _

theorem gap_eq (h : S.Limit φ u) (ht : 0 ≤ t) (hr : 0 ≤ r) :
    gap b γ (u t) (u r) = ∫ s, total γ s (u t) (u r) ∂angleMeasure b := by
  have ht' := (h.density t ht).measurable
  have hr' := (h.density r hr).measurable
  have hi : Integrable (fun s => total γ s (u t) (u r)) (angleMeasure b) :=
    (S.base.first.abs.const_mul _).mono'
      (total_meas γ ht' hr').aestronglyMeasurable (ae_of_all _ (total_bound h ht hr))
  have he := ((h.difference_integrable ht).sub (h.difference_integrable hr)).abs
  simp only [Pi.sub_apply] at he
  have hm := ((difference_meas ht').sub (difference_meas hr')).abs
  apply (ENNReal.ofReal_eq_ofReal_iff (gap_nn _ _ _ _) (integral_nonneg
    (fun _ => total_nn _ _ _ _))).mp
  rw [gap,ofReal_integral_eq_lintegral_ofReal he (ae_of_all _ fun _ => abs_nonneg _),
    ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => total_nn _ _ _ _),
    law_spin _ _ hm.ennreal_ofReal]
  refine lintegral_congr (fun s => ?_)
  have ha := deviation_expected S.soft (h.density t ht) (h.density r hr) (h.cubic ht)
    (h.cubic hr) zero_lt_one s
  rw [total,ofReal_integral_eq_lintegral_ofReal ha.integrable
    (ae_of_all _ fun _ => abs_nonneg _)]
  apply lintegral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (spinLaw_pos γ)] with z hz
  simp only [deviation,difference_eq _ _ _ hz,orbitChange_eq]

theorem gap_zero (h : S.Limit φ u) (ht : 0 ≤ t) :
    Tendsto (fun r => gap b γ (u t) (u r)) (𝓝[Ici 0] t) (𝓝 0) :=
  (angular_zero h ht).congr' ((eventually_mem_nhdsWithin (s := Ici 0)).mono
    fun _ hr => (gap_eq h ht hr).symm)

end FengWangKac.Boltzmann.Continuation.Viscosity.StrongLimit
