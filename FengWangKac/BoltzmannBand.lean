import FengWangKac.BoltzmannEntropyChain

/-! # Densities bounded above and away from zero on a fixed region -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann

open scoped ENNReal
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

variable {X Y : ℝ → Space μ} {x y u v : Space μ} {t d : ℝ}
variable {S : Set α} {M : ℝ} {F : α → ℝ}

theorem memLp_supported {B : ℝ} (hs : MeasurableSet S) (hi : μ S ≠ ∞)
    (hm : AEStronglyMeasurable F μ) (hb : ∀ᵐ a ∂μ, ‖F a‖ ≤ S.indicator (fun _ => B) a) :
    MemLp F 2 μ :=
  (memLp_indicator_const 2 hs B (Or.inr hi)).mono' hm hb

theorem log_bound {u : ℝ} (hd : 0 < d) (hu : u ∈ Icc d M) :
    |log u| ≤ max |log d| |log M| := by
  have hp := hd.trans_le hu.1
  exact abs_le.mpr ⟨(neg_le.mpr ((neg_le_abs _).trans (le_max_left _ _))).trans
    (log_le_log hd hu.1),((log_le_log hp hu.2).trans (le_abs_self _)).trans (le_max_right _ _)⟩

structure Band {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (S : Set α) (d M : ℝ) (F : α → ℝ) : Prop where
  floor : 0 < d
  order : d ≤ M
  measurable : AEStronglyMeasurable F μ
  bounds : ∀ᵐ a ∂μ, (a ∈ S → F a ∈ Icc d M) ∧ (a ∉ S → F a = 0)

namespace Band

theorem nonneg (h : Band μ S d M F) : ∀ᵐ a ∂μ, 0 ≤ F a := by
  filter_upwards [h.bounds] with a ha
  by_cases hs : a ∈ S
  · exact h.floor.le.trans (ha.1 hs).1
  exact (ha.2 hs).ge

theorem dominated (h : Band μ S d M F) :
    ∀ᵐ a ∂μ, ‖F a‖ ≤ S.indicator (fun _ => M) a := by
  filter_upwards [h.bounds,h.nonneg] with a ha hp
  rw [Real.norm_of_nonneg hp]
  by_cases hs : a ∈ S
  · rw [indicator_of_mem hs]
    exact (ha.1 hs).2
  rw [indicator_of_notMem hs,ha.2 hs]

theorem memLp (h : Band μ S d M F) (hs : MeasurableSet S) (hi : μ S ≠ ∞) :
    MemLp F 2 μ := memLp_supported hs hi h.measurable h.dominated

theorem integrable (h : Band μ S d M F) (hs : MeasurableSet S) (hi : μ S ≠ ∞) :
    Integrable F μ := ((integrableOn_const (C := M) hi).integrable_indicator hs).mono'
      h.measurable h.dominated

theorem log_dominated (h : Band μ S d M F) :
    ∀ᵐ a ∂μ, ‖log (F a)‖ ≤ S.indicator (fun _ => max |log d| |log M|) a := by
  filter_upwards [h.bounds] with a ha
  by_cases hs : a ∈ S
  · rw [indicator_of_mem hs]
    exact log_bound h.floor (ha.1 hs)
  simp only [indicator_of_notMem hs,ha.2 hs,log_zero,norm_zero,le_refl]

theorem log_memLp (h : Band μ S d M F) (hs : MeasurableSet S) (hi : μ S ≠ ∞) :
    MemLp (fun a => log (F a)) 2 μ :=
  memLp_supported hs hi h.measurable.aemeasurable.log.aestronglyMeasurable h.log_dominated

theorem primitive_integrable (h : Band μ S d M F) (hs : MeasurableSet S) (hi : μ S ≠ ∞) :
    Integrable (fun a => primitive (F a)) μ :=
  ((h.memLp hs hi).integrable_mul (h.log_memLp hs hi)).sub (h.integrable hs hi)

theorem compare {Y : α → ℝ} (h : Band μ S d M F) (hy : Band μ S d M Y) :
    ∀ᵐ a ∂μ, Y a = 0 ∧ F a = 0 ∨ 0 ≤ Y a ∧ d ≤ F a := by
  filter_upwards [h.bounds,hy.bounds,hy.nonneg] with a ha hb hc
  by_cases hs : a ∈ S
  · exact Or.inr ⟨hc,(ha.1 hs).1⟩
  exact Or.inl ⟨hb.2 hs,ha.2 hs⟩

end Band
end FengWangKac.Boltzmann
