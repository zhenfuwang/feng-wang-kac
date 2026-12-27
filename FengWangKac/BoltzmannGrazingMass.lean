import FengWangKac.BoltzmannGrazingTail
import FengWangKac.BoltzmannHalfAngle
import FengWangKac.BoltzmannExpected

/-! # Finite frequency after regularization and a uniform second angular moment -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Boltzmann

variable {b : Angular} {ε γ ν θ s t r c a L C T R D m M : ℝ}
variable {σ τ ω e d : Direction} {v w y z : Velocity} {p : Pair}
variable {f g h : Velocity → ℝ} {β : ℝ → ℝ}

open Sums

theorem regularAngles_le (hν : 0 < ν) (hε : 0 < ε) (b : Angular) (θ : ℝ) :
    regularAngles b ν θ ε ≤ angleMeasure b := by
  refine (withDensity_mono (μ := angleMeasure b) (g := fun _ => 1) ?_).trans_eq withDensity_one
  filter_upwards with s
  exact ENNReal.ofReal_le_one.mpr (grazingTilt_le hε hν θ s)

theorem angleMeasure_expected (b : Angular) :
    Expected (angleMeasure b) (fun s => sin s^2) b.betaTwo := by
  have hn : ∀ᵐ s ∂angleMeasure b, 0 ≤ sin s ^ 2 := ae_of_all _ fun _ => sq_nonneg _
  have hi : Integrable (fun s => sin s^2) (angleMeasure b) := by
    refine ⟨(by fun_prop : Measurable (fun s => sin s^2)).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_ofReal hn,angleMeasure_second]
    exact ENNReal.ofReal_lt_top
  refine ⟨hi,?_⟩
  have h := (ofReal_integral_eq_lintegral_ofReal hi hn).trans (angleMeasure_second b)
  exact (ENNReal.ofReal_le_ofReal_iff b.second_pos.le).mp h.le

variable {ρ : Measure ℝ}

theorem angular_expected (h : ρ ≤ angleMeasure b) :
    Expected ρ (fun s => sin s^2) b.betaTwo :=
  ⟨(angleMeasure_expected b).integrable.mono_measure h,
    (integral_mono_measure h (ae_of_all _ fun _ => sq_nonneg _)
      (angleMeasure_expected b).integrable).trans (angleMeasure_expected b).le⟩

theorem angular_range (hb : b.Folded) (h : ρ ≤ angleMeasure b) :
    ∀ᵐ s ∂ρ, FoldAngle s := (ae_mono h) (angleMeasure_range hb)

theorem FoldAngle.sin_pos (h : FoldAngle θ) : 0 < sin θ :=
  Real.sin_pos_of_pos_of_lt_pi h.1 (by linarith [h.2,Real.pi_pos])

theorem FoldAngle.sin_le (h : FoldAngle θ) (hs : FoldAngle s) (he : θ ≤ s) : sin θ ≤ sin s :=
  Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [h.1,Real.pi_pos]) hs.2 he

theorem angular_far_finite (hb : b.Folded) (h : ρ ≤ angleMeasure b) (hθ : FoldAngle θ) :
    IsFiniteMeasure (ρ.restrict (Ioc 0 θ)ᶜ) := by
  apply (integrable_const_iff_isFiniteMeasure (pow_pos hθ.sin_pos 2).ne').mp
  refine (angular_expected h).integrable.restrict.mono' aestronglyMeasurable_const ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc.compl,
    ae_restrict_of_ae (angular_range hb h)] with s hs hr
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ hθ.sin_pos.le
    (hθ.sin_le hr (le_of_not_ge fun he => hs ⟨hr.1,he⟩)) 2

theorem PowerAngles.finite (h : PowerAngles b β ν θ c C) (hε : 0 < ε) :
    IsFiniteMeasure (regularAngles b ν θ ε) := by
  have hi : IsFiniteMeasure ((regularAngles b ν θ ε).restrict (Ioc 0 θ)) := by
    rw [h.regular_restrict hε]
    apply isFiniteMeasure_withDensity
    rw [← ofReal_integral_eq_lintegral_ofReal (h.density_integrable hε)
      ((ae_restrict_mem measurableSet_Ioc).mono fun _ ht => (h.density_pos hε ht).le)]
    exact ENNReal.ofReal_ne_top
  have hj := angular_far_finite h.folded (regularAngles_le h.exponent.1 hε b θ) h.angle
  apply (integrable_const_iff_isFiniteMeasure (one_ne_zero : (1:ℝ) ≠ 0)).mp
  rw [← integrableOn_univ,← union_compl_self (Ioc 0 θ),integrableOn_union]
  exact ⟨integrable_const (1:ℝ),integrable_const _⟩

end FengWangKac.Boltzmann
