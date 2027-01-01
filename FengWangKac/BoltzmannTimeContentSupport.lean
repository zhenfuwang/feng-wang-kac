import FengWangKac.BoltzmannTimeContentIncrement

/-! # The associated Stieltjes measure is finite and supported on the compact set -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal Topology

namespace FengWangKac.Boltzmann.Continuation.Viscosity
namespace TimeContent

variable {E : Set ℝ} {P R W : ℕ → ℝ} {a b x y s t r d ε : ℝ}
variable {F : Finset (ℕ × ℝ)} {n i : ℕ}

theorem Data.off (h : Data E R P) (hx : x ∉ E) :
    ∃ V ∈ 𝓝 x, h.mono.stieltjesFunction.measure V = 0 := by
  obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp h.compact.isClosed.isOpen_compl x hx
  let a := x-r/2
  let b := x+r/2
  let c := x+3*r/4
  have ha : a < x := by unfold a;linarith
  have hh : x < b := by unfold b;linarith
  have hd : b < c := by unfold b c;linarith
  refine ⟨Ioc a b,Ioc_mem_nhds ha hh,?_⟩
  rw [StieltjesFunction.measure_Ioc,ENNReal.ofReal_eq_zero,sub_nonpos]
  refine (h.mono.rightLim_le hd).trans ((h.constant ?_).trans (h.mono.le_rightLim le_rfl))
  intro y hy hz
  refine hb (show y ∈ Metric.ball x r from ?_) hy
  rw [mem_ball,Real.dist_eq,abs_lt]
  unfold a c at hz
  constructor <;> linarith [hz.1,hz.2]

theorem Data.support (h : Data E R P) : h.mono.stieltjesFunction.measure Eᶜ = 0 := by
  refine measure_null_of_locally_null Eᶜ (fun x hx => ?_)
  obtain ⟨V,hV,hz⟩ := h.off hx
  exact ⟨V,mem_nhdsWithin_of_mem_nhds hV,hz⟩

theorem Data.left (h : Data E R P) : Tendsto h.mono.stieltjesFunction atBot (𝓝 0) := by
  obtain ⟨a,ha⟩ := h.compact.bddBelow
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_lt_atBot (a-1)] with x hx
  refine le_antisymm ((h.nonneg x).trans (h.mono.le_rightLim le_rfl)) ?_
  exact (h.mono.rightLim_le hx).trans_eq (h.zero fun y hy =>
    (sub_lt_self a one_pos).trans_le (ha hy))

theorem Data.right (h : Data E R P) (hx : x ∈ upperBounds E) :
    Tendsto h.mono.stieltjesFunction atTop (𝓝 (prefixCost E R P x)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop x] with y hy
  refine le_antisymm (h.mono.le_rightLim hy) ?_
  exact (h.mono.rightLim_le (lt_add_one y)).trans
    (h.constant fun z hz h' => (hx hz).not_gt h'.1)

theorem Data.finite (h : Data E R P) : IsFiniteMeasure h.mono.stieltjesFunction.measure := by
  obtain ⟨x,hx⟩ := h.compact.bddAbove
  exact h.mono.stieltjesFunction.isFiniteMeasure h.left (h.right hx)

end TimeContent
end FengWangKac.Boltzmann.Continuation.Viscosity
