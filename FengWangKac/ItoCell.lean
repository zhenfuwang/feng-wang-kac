import FengWangKac.ItoMesh

/-! # Almost everywhere identification of the endpoints of a clipped cell -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Ito

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {Q : Measure Ω}
  {s t r a b T c A B : ℝ} {D : Set Ω}
variable {ℱ : Filtration ℝ mΩ} {H G : Ω → ℂ} {Y Z : ℝ → Ω → ℂ} {u v : ℝ × Ω → ℂ}
open KacProcess.Grid
variable {n k : ℕ}

def node (s t : ℝ) (n k : ℕ) := clip s t (point n k)

theorem node_mono (s t : ℝ) (n : ℕ) : Monotone (node s t n) :=
  (clip_mono s t).comp (point_mono n).monotone

theorem cell_index (hst : s ≤ t)
    (hr : r ∈ Ioo (node s t n k) (node s t n (k+1))) : index n r = k := by
  have h₁ : point n k < r := by
    by_contra! he
    have h := hr.2.trans_le (clip_mem hst (point n (k+1))).2
    exact (not_le_of_gt hr.1) (le_min h.le (le_max_of_le_right he))
  have h₂ : r < point n (k+1) := by
    by_contra! he
    have h := (clip_mem hst (point n k)).1.trans_lt hr.1
    exact (not_le_of_gt hr.2) (min_le_of_right_le (max_le h.le he))
  have ha := (point_mono n).lt_iff_lt.mp (h₁.trans (lt_next n r))
  have hb := (point_mono n).lt_iff_lt.mp
    ((lower_le n ((point_nonneg n k).trans h₁.le)).trans_lt h₂)
  omega

theorem cell_ae (Q : Measure Ω) (hst : s ≤ t) (n k : ℕ) :
    ∀ᵐ w ∂window Q (node s t n k) (node s t n (k+1)),
      left s t n w.1 = node s t n k ∧ right s t n w.1 = node s t n (k+1) := by
  have hh : ∀ᵐ r ∂volume.restrict (Ioc (node s t n k) (node s t n (k+1))),
      left s t n r = node s t n k ∧ right s t n r = node s t n (k+1) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    simp only [left,right,lower,cell_index hst hr,node,point_succ,and_self]
  exact Measure.quasiMeasurePreserving_fst.ae hh

end FengWangKac.Ito
