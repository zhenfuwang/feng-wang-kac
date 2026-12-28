import FengWangKac.ItoCell

/-! # Telescoping a balance over clipped mesh cells -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Ito

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {Q : Measure Ω}
  {s t r a b T c A B : ℝ} {D : Set Ω}
variable {ℱ : Filtration ℝ mΩ} {H G : Ω → ℂ} {Y Z : ℝ → Ω → ℂ} {u v : ℝ × Ω → ℂ}
open KacProcess.Grid
variable {n k : ℕ}

variable [IsFiniteMeasure Q]

theorem node_first (hs : 0 ≤ s) (hst : s ≤ t) (n : ℕ) : node s t n 0 = s := by
  simp only [node,clip,point,Nat.cast_zero,zero_mul,max_eq_left hs,min_eq_right hst]

theorem node_last (s t : ℝ) (n : ℕ) : node s t n (index n t + 1) = t :=
  min_eq_left ((lt_next n t).le.trans (le_max_right _ _))

theorem telescope_cells (hs : 0 ≤ s) (hst : s ≤ t)
    (f : ℝ → ℂ) (hi : Integrable u (window Q s t)) (n : ℕ)
    (h : ∀ k, f (node s t n (k+1)) - f (node s t n k) =
      ∫ w, u w ∂window Q (node s t n k) (node s t n (k+1))) :
    f t - f s = ∫ w, u w ∂window Q s t := by
  have he (k : ℕ) : f (node s t n k) - f s = ∫ w, u w ∂window Q s (node s t n k) := by
    induction k with
    | zero => simp [node_first hs hst,window]
    | succ k ih =>
      have hm : s ≤ node s t n k := (clip_mem hst (point n k)).1
      have hn : node s t n k ≤ node s t n (k+1) := node_mono s t n (Nat.le_succ k)
      have hb : node s t n (k+1) ≤ t := (clip_mem hst _).2
      rw [window_add hm hn (hi.mono_measure (window_mono Q le_rfl hb)),← ih,← h k]
      ring
  simpa only [node_last] using he (index n t + 1)

end FengWangKac.Ito
