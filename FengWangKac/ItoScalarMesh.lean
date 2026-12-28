import FengWangKac.ItoPhaseSlope

/-! # A scalar chain rule on each time partition -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Ito

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {Q : Measure Ω}
  {s t r a b T c A B : ℝ} {D : Set Ω}
variable {ℱ : Filtration ℝ mΩ} {H G : Ω → ℂ} {Y Z : ℝ → Ω → ℂ} {u v : ℝ × Ω → ℂ}
open KacProcess.Grid
variable {n k : ℕ}

theorem scalar_mesh {f : ℝ → ℝ} {g : ℝ → ℂ} (hs : 0 ≤ s) (hst : s ≤ t)
    (hi : IntegrableOn g (Ioc s t)) (n : ℕ)
    (he : ∀ a b, s ≤ a → a ≤ b → b ≤ t →
      (∀ᵐ r ∂volume.restrict (Ioc a b), left s t n r = a ∧ right s t n r = b) →
      phase (f b) - phase (f a) = ∫ r in Ioc a b, g r) :
    phase (f t) - phase (f s) = ∫ r in Ioc s t, g r := by
  have hc := hi.integrable.comp_fst (Measure.dirac ())
  have hp (k : ℕ) : ∀ᵐ r ∂volume.restrict (Ioc (node s t n k) (node s t n (k+1))),
      left s t n r = node s t n k ∧ right s t n r = node s t n (k+1) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    simp only [left,right,lower,cell_index hst hr,node,point_succ,and_self]
  have hd (a b : ℝ) :
      (∫ w, g w.1 ∂window (Measure.dirac ()) a b) = ∫ r in Ioc a b, g r := by
    rw [integral_fun_fst]
    simp
  rw [← hd]
  refine telescope_cells hs hst (fun r => phase (f r)) hc n ?_
  intro k
  rw [hd]
  exact he _ _ (clip_mem hst _).1 (node_mono s t n (Nat.le_succ k)) (clip_mem hst _).2 (hp k)

end FengWangKac.Ito
