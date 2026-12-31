import FengWangKac.BoltzmannHSUcPartner
import FengWangKac.BoltzmannHSUcPulse
import FengWangKac.BoltzmannAngularPowers

/-! # Uniform data for the shifted collision comparison -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Appendix.ClassicalUpgrade
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {v w x y z ξ η ξ' η' : Velocity} {f g : Velocity → ℝ}
variable {u : ℝ → Velocity → ℝ} {H J : ℝ → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ} {b : Angular} {X : Spin}
variable {p q p' q' : ℝ}

open Decay

theorem Profile.increase (h : Profile f M) (hm : M ≤ K) : Profile f K :=
  ⟨fun v => (h.value v).trans (mul_le_mul_of_nonneg_right hm (tail_pos _ _).le),
    fun v w => (h.lip v w).trans (mul_le_mul_of_nonneg_right hm (norm_nonneg _))⟩

theorem Control.increase (h : Control f M) (hm : M ≤ K) : Control f K :=
  ⟨h.pos.trans_le hm,h.base.increase hm,fun hξ hp => (h.step hξ hp).increase hm,
    fun hξ hp v => (h.error hξ hp v).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hm hp.1.le) (tail_pos _ _).le)⟩

structure Data (f : Velocity → ℝ) (M C a : ℝ) : Prop where
  ctrl : Control f M
  density : PositiveDensity f
  second : Second 8 f M
  nonneg : 0 ≤ C
  decay : 0 < a
  gaussian : ∀ ⦃ξ η p q p' q' δ⦄, Steps ξ η p q p' q' δ →
    ∀ w, |gap ξ η p q p' q' f w| ≤ bell C a w

theorem Data.background (h : Data f M C a) : Background f M :=
  ⟨h.second.continuous,fun w => (h.density.pos w).le,
    fun w => (le_abs_self _).trans (h.ctrl.base.bound w),
    ⟨h.density.integrable,h.density.mass.le⟩⟩

theorem data (C a L : ℝ) :
    ∃ M > 0, ∀ ⦃f c A⦄, LogSlice f c C a A L → Data f M (2*mixedCost C a L) (a/8) := by
  obtain ⟨K,hk,h⟩ := control C a L
  refine ⟨max K (secondPrice C a L 8),hk.trans_le (le_max_left _ _),?_⟩
  intro f c A hf
  have hm : 0 ≤ mixedCost C a L :=
    mul_nonneg (gradientCost_nonneg hf.bounds.upper_pos hf.bounds.decay hf.logControl.nonneg)
      (exp_pos _).le
  have ha := hf.bounds.decay
  refine ⟨(h hf).increase (le_max_left _ _),hf.density,
    (slice_second hf 8).mono (le_max_right _ _),by positivity,by positivity,?_⟩
  intro ξ η p q p' q' δ he w
  exact (abs_sub _ _).trans ((add_le_add
    (mixed_gaussian hf he.left he.right (short he.first he.unit) (short he.second he.unit) w)
    (mixed_gaussian hf he.left he.right (short he.third he.unit) (short he.fourth he.unit) w)).trans_eq
      (by unfold bell; ring))

theorem Data.gap_meas (h : Data f M C a) (ξ η : Velocity) (p q p' q' : ℝ) :
    Measurable (gap ξ η p q p' q' f) := by
  have hm := h.second.continuous.measurable
  unfold gap mixed diff
  fun_prop

theorem Data.gap_tail (h : Data f M C a) (he : Steps ξ η p q p' q' δ) (v : Velocity) :
    |gap ξ η p q p' q' f v| ≤ 2*M * tail 8 v := by
  rw [mul_assoc,two_mul]
  exact (abs_sub _ _).trans (add_le_add
    (mixed_bound h.second he.left he.right (short he.first he.unit) (short he.second he.unit) v)
    (mixed_bound h.second he.left he.right (short he.third he.unit) (short he.fourth he.unit) v))

end Appendix.ClassicalUpgrade
end FengWangKac.Boltzmann
