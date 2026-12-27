import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # A maximum principle for a bounded family of scalar evolutions -/

noncomputable section
open Real Set Filter
open scoped Topology

namespace FengWangKac.Boltzmann

variable {L M C D s t T : ℝ}


theorem integrating_upper {y : ℝ → ℝ} (ht : 0 ≤ t)
    (hc : ContinuousOn y (Icc 0 t)) (h0 : y 0 ≤ C)
    (hd : ∀ s ∈ Ioo (0:ℝ) t, ∃ d, HasDerivAt y d s ∧ d ≤ L*(M-y s)) :
    y t ≤ M + (C-M)*exp (-(L*t)) := by
  let f := fun s => (y s-M)*exp (L*s)
  have hf : ContinuousOn f (Icc 0 t) :=
    (hc.sub continuousOn_const).mul ((continuous_const.mul continuous_id).rexp.continuousOn)
  have he (s) (hs : s ∈ interior (Icc (0:ℝ) t)) :
      ∃ d, HasDerivAt f d s ∧ d ≤ 0 := by
    rw [interior_Icc] at hs
    obtain ⟨d,h₁,h₂⟩ := hd s hs
    have h₃ : HasDerivAt (fun r => exp (L*r)) (exp (L*s)*L) s := by
      simpa using ((hasDerivAt_id' s).const_mul L).exp
    refine ⟨_,(h₁.sub_const M).mul h₃,?_⟩
    linarith only [mul_le_mul_of_nonneg_right h₂ (exp_pos (L*s)).le]
  have hm : AntitoneOn f (Icc 0 t) := antitoneOn_of_deriv_nonpos (convex_Icc 0 t) hf
    (fun s hs => (he s hs).choose_spec.1.differentiableAt.differentiableWithinAt)
    (fun s hs => (he s hs).choose_spec.1.deriv.le.trans (he s hs).choose_spec.2)
  have hh := hm (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  simp only [f,mul_zero,exp_zero,mul_one] at hh
  rw [Real.exp_neg,← div_eq_mul_inv,add_comm M,← sub_le_iff_le_add,
    le_div_iff₀ (exp_pos _)]
  exact hh.trans (sub_le_sub h0 le_rfl)

/-- No compactness, attainment of the maximum, or continuity in the index is required. -/
theorem family_maximum {ι : Type*} {Y : ℝ → ι → ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T)
    (hc : ∀ i, ContinuousOn (fun s => Y s i) (Icc 0 T))
    (h0 : ∀ i, Y 0 i ≤ C)
    (hu : ∀ s ∈ Icc (0:ℝ) T, ∀ i, Y s i ≤ D)
    (hd : ∀ s ∈ Ioo (0:ℝ) T, ∀ M, (∀ j, Y s j ≤ M) → ∀ i,
      ∃ d, HasDerivAt (fun t => Y t i) d s ∧ d ≤ L*(M-Y s i)) (i : ι) :
    Y T i ≤ C := by
  let S := {v | ∃ s ∈ Icc (0:ℝ) T, ∃ j, Y s j = v}
  have hs : S.Nonempty := ⟨Y T i,T,right_mem_Icc.mpr hT,i,rfl⟩
  have hb : BddAbove S := ⟨D,by rintro _ ⟨s,h,j,rfl⟩; exact hu s h j⟩
  let M := sSup S
  have he (s) (h : s ∈ Icc (0:ℝ) T) (j) : Y s j ≤ M := le_csSup hb ⟨s,h,j,rfl⟩
  suffices M ≤ C from (he T (right_mem_Icc.mpr hT) i).trans this
  by_contra! h
  have hsup : M ≤ M + (C-M)*exp (-(L*T)) := by
    apply csSup_le hs
    rintro _ ⟨s,hs',j,rfl⟩
    refine (integrating_upper (L := L) (M := M) hs'.1
      ((hc j).mono (Icc_subset_Icc le_rfl hs'.2)) (h0 j) ?_).trans ?_
    · intro r hr
      have hr' : r ∈ Ioo (0:ℝ) T := ⟨hr.1,hr.2.trans_le hs'.2⟩
      exact hd r hr' M (he r (Ioo_subset_Icc_self hr')) j
    exact add_le_add le_rfl (mul_le_mul_of_nonpos_left
      (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hs'.2 hL))) (sub_nonpos.mpr h.le))
  exact (not_le.mpr (add_lt_of_neg_right M
    (mul_neg_of_neg_of_pos (sub_neg.mpr h) (exp_pos _)))) hsup

end FengWangKac.Boltzmann
