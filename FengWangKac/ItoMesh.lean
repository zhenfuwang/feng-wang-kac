import FengWangKac.ItoBalance
import FengWangKac.KacGridProjection

/-! # Clipped time meshes for product identities -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Ito

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {Q : Measure Ω}
  {s t r a b T c A B : ℝ} {D : Set Ω}
variable {ℱ : Filtration ℝ mΩ} {H G : Ω → ℂ} {Y Z : ℝ → Ω → ℂ} {u v : ℝ × Ω → ℂ}
open KacProcess.Grid
variable {n k : ℕ}

def clip (s t r : ℝ) : ℝ := min t (max s r)

theorem clip_mono (s t : ℝ) : Monotone (clip s t) := fun _ _ h =>
  min_le_min_left _ (max_le_max le_rfl h)

theorem clip_mem (hst : s ≤ t) (r : ℝ) : clip s t r ∈ Icc s t :=
  ⟨le_min hst (le_max_left _ _),min_le_left _ _⟩

theorem clip_eq (hr : r ∈ Icc s t) : clip s t r = r := by
  rw [clip,max_eq_right hr.1,min_eq_right hr.2]

def left (s t : ℝ) (n : ℕ) (r : ℝ) := clip s t (lower n r)
def right (s t : ℝ) (n : ℕ) (r : ℝ) := clip s t (lower n r + width n)

theorem left_measurable (s t : ℝ) (n : ℕ) : Measurable (left s t n) :=
  ((clip_mono s t).comp ((point_mono n).monotone.comp (index_mono n))).measurable

theorem right_measurable (s t : ℝ) (n : ℕ) : Measurable (right s t n) := by
  have h : Monotone (fun r => lower n r + width n) :=
    fun _ _ he => add_le_add_right ((point_mono n).monotone (index_mono n he)) _
  exact ((clip_mono s t).comp h).measurable

theorem width_zero : Tendsto width atTop (𝓝 0) := by
  have h : Tendsto scale atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)
  simpa only [show width = fun n => scale n ^ 4 from funext width_eq,zero_pow (by decide : 4 ≠ 0)]
    using h.pow 4

theorem lower_tendsto (hr : 0 ≤ r) : Tendsto (fun n => lower n r) atTop (𝓝 r) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (show Tendsto (fun n => r - width n) atTop (𝓝 r) by simpa using tendsto_const_nhds.sub width_zero)
    tendsto_const_nhds _ (fun n => lower_le n hr)
  intro n
  linarith only [lower_error n r]

theorem mesh_tendsto (hs : 0 ≤ s) (hr : r ∈ Icc s t) :
    Tendsto (fun n => left s t n r) atTop (𝓝 r) ∧
    Tendsto (fun n => right s t n r) atTop (𝓝 r) := by
  have hc : Continuous (clip s t) := by unfold clip; fun_prop
  have he := hc.tendsto r
  rw [clip_eq hr] at he
  have hl := lower_tendsto (hs.trans hr.1)
  exact ⟨he.comp hl,he.comp (by simpa only [add_zero] using hl.add width_zero)⟩

end FengWangKac.Ito
