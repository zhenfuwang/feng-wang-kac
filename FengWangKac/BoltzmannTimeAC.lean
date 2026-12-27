import FengWangKac.BoltzmannTimeFubini
import FengWangKac.BoltzmannReference

/-! # Absolutely continuous references on a compact time interval -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann

variable {n : ℕ} {i j : Fin n} {W W' : Rate} {L M : ℝ}
variable {F G : Configuration n → ℝ} {x y : State n} {t : ℝ}
variable {b : Angular} {γ ε δ : ℝ}
variable {f : Velocity → ℝ} {a C : ℝ}
variable {S : Set (Configuration n)} {d R : ℝ} {X Y : ℝ → State n}
  {U : ℝ → Configuration n → ℝ}
variable {u : ℝ → Velocity → ℝ} {A : Velocity → ℝ} {k : Fin n}
variable {D : ℝ → Velocity → ℝ} {T s c m : ℝ}

/-- Absolute continuity in integral form, with bounds needed only on a
fixed velocity ball. The exceptional set of velocities is independent of time. -/
structure TimeReference (u D : ℝ → Velocity → ℝ) (a T R d M : ℝ) : Prop where
  ordered : a ≤ T
  floor : 0 < d
  constants : d ≤ M
  density : ∀ t ∈ Icc a T, PositiveDensity (u t)
  measurable : Measurable (Function.uncurry u)
  measurable_derivative : Measurable (Function.uncurry D)
  bounds : ∀ t ∈ Icc a T, ∀ v, ‖v‖ ≤ R → u t v ∈ Icc d M
  derivative_bound : ∀ t ∈ Icc a T, ∀ v, ‖v‖ ≤ R → |D t v| ≤ M
  primitive : ∀ᵐ v ∂volume, ‖v‖ ≤ R → ∀ s ∈ Icc a T, u s v = u a v + ∫ r in a..s, D r v

theorem log_distance {x y : ℝ} (hd : 0 < d) (hx : d ≤ x) (hy : d ≤ y) :
    |log x - log y| ≤ |x-y| / d := by
  have hw : ∀ z w, d ≤ z → d ≤ w → log z - log w ≤ |z-w| / d := by
    intro z w hz hw
    have hp := hd.trans_le hw
    rw [← log_div (hd.trans_le hz).ne' hp.ne']
    apply (log_le_sub_one_of_pos (div_pos (hd.trans_le hz) hp)).trans
    rw [← div_self hp.ne',← sub_div]
    exact (div_le_div_of_nonneg_right (le_abs_self _) hp.le).trans
      (div_le_div_of_nonneg_left (abs_nonneg _) hd hw)
  rw [abs_sub_le_iff]
  exact ⟨hw x y hx hy,by rw [abs_sub_comm]; exact hw y x hy hx⟩

namespace TimeReference

theorem interval (h : TimeReference u D a T R d M) (v : Velocity) (hv : ‖v‖ ≤ R) :
    IntervalIntegrable (fun r => D r v) volume a T := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le h.ordered]
  refine (integrableOn_const (C := M) (measure_Icc_lt_top (a := a) (b := T)).ne).mono'
    (h.measurable_derivative.comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
  exact (Real.norm_eq_abs _).le.trans (h.derivative_bound r hr v hv)

theorem difference (h : TimeReference u D a T R d M)
    (ht : t ∈ Icc a T) (hs : s ∈ Icc a T) :
    ∀ᵐ v ∂volume, ‖v‖ ≤ R → |u t v - u s v| ≤ M * |t-s| := by
  filter_upwards [h.primitive] with v hv hu
  have hi := h.interval v hu
  have hs' := hi.mono_set (c := a) (d := s)
    (by rw [uIcc_of_le h.ordered]; exact uIcc_subset_Icc (left_mem_Icc.mpr h.ordered) hs)
  have ht' := hi.mono_set (c := s) (d := t)
    (by rw [uIcc_of_le h.ordered]; exact uIcc_subset_Icc hs ht)
  rw [hv hu t ht,hv hu s hs,add_sub_add_left_eq_sub,
    ← intervalIntegral.integral_add_adjacent_intervals hs' ht',add_sub_cancel_left,
    ← Real.norm_eq_abs]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro r hr
  rw [Real.norm_eq_abs]
  exact h.derivative_bound r (uIcc_subset_Icc hs ht (uIoc_subset_uIcc hr)) v hu

theorem derivative (h : TimeReference u D a T R d M) :
    ∀ᵐ t ∂volume, t ∈ Ioo a T → ∀ᵐ v ∂volume, ‖v‖ ≤ R →
      HasDerivAt (fun r => u r v) (D t v) t :=
  time_fubini (S := {v : Velocity | ‖v‖ ≤ R}) h.ordered
    (measurableSet_le measurable_id.norm measurable_const) h.measurable h.measurable_derivative
    h.interval h.primitive

end TimeReference
end FengWangKac.Boltzmann
