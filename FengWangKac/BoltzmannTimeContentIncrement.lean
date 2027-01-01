import FengWangKac.BoltzmannTimeContentPrefix

/-! # An interval extension bound for the cumulative covering cost -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal Topology

namespace FengWangKac.Boltzmann.Continuation.Viscosity
namespace TimeContent

variable {E : Set ℝ} {P R W : ℕ → ℝ} {a b x y s t r d ε : ℝ}
variable {F : Finset (ℕ × ℝ)} {n i : ℕ}

theorem Data.increment (h : Data E R P)
    (hc : ∀ y ∈ Ioc s t, y ∈ Metric.ball x (2 * R i)) :
    prefixCost E R P t ≤ prefixCost E R P s + P i := by
  classical
  rw [← sub_le_iff_le_add]
  apply le_csInf (h.nonempty s)
  rintro _ ⟨F,hF,rfl⟩
  rw [sub_le_iff_le_add]
  have he : Covers (E ∩ Iic t) R (insert (i,x) F) := by
    intro y hy
    rcases le_or_gt y s with h₁|h₁
    · obtain ⟨z,hz,hh⟩ := hF y ⟨hy.1,h₁⟩
      exact ⟨z,Finset.mem_insert_of_mem hz,hh⟩
    exact ⟨(i,x),Finset.mem_insert_self _ _,hc y ⟨h₁,hy.2⟩⟩
  refine (h.le_cover he).trans ?_
  by_cases hi : (i,x) ∈ F
  · rw [Finset.insert_eq_of_mem hi]
    exact le_add_of_nonneg_right (h.price _)
  rw [Finset.sum_insert hi,add_comm]

theorem Data.stieltjes_bound (h : Data E R P) (i : ℕ) (s : ℝ) :
    h.mono.stieltjesFunction.measure.real (Ico s (s+R i)) ≤ P i := by
  have hi := h.length i
  let a := s-R i
  let b := s+R i
  let c := s+2*R i
  have he : Ico s (s+R i) ⊆ Ioc a b :=
    fun y hy => ⟨(sub_lt_self s hi).trans_le hy.1,hy.2.le⟩
  have hm := measure_mono (μ := h.mono.stieltjesFunction.measure) he
  rw [StieltjesFunction.measure_Ioc] at hm
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top hm).trans ?_
  rw [ENNReal.toReal_ofReal (sub_nonneg.mpr (h.mono.stieltjesFunction.mono
    (show a ≤ b by unfold a b;linarith))),sub_le_iff_le_add']
  have hd : b < c := by unfold b c;linarith
  have hx : prefixCost E R P c ≤ prefixCost E R P a + P i := by
    apply h.increment (x := s+R i/2)
    intro y hy
    rw [mem_ball,Real.dist_eq,abs_lt]
    unfold a c at hy
    constructor <;> linarith [hy.1,hy.2]
  exact (h.mono.rightLim_le hd).trans (hx.trans
    (add_le_add (h.mono.le_rightLim le_rfl) le_rfl))

theorem Data.constant (h : Data E R P) (he : ∀ y ∈ E, y ∉ Ioc s t) :
    prefixCost E R P t ≤ prefixCost E R P s := by
  apply le_csInf (h.nonempty s)
  rintro _ ⟨F,hF,rfl⟩
  exact h.le_cover fun y hy => hF y ⟨hy.1,le_of_not_gt fun hz => he y hy.1 ⟨hz,hy.2⟩⟩

end TimeContent
end FengWangKac.Boltzmann.Continuation.Viscosity
