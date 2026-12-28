import FengWangKac.ItoPairLimit

/-! # Removing restrictions to an exhaustion by initial events -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Ito

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {Q : Measure Ω}
  {s t r a b T c A B : ℝ} {D : Set Ω}
variable {ℱ : Filtration ℝ mΩ} {M L : ℝ → Ω → ℝ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] {u v : ℝ × Ω → E}
variable {S R : Space Ω E} {p q : Pair Ω E}

variable {A : ℕ → Set Ω}

theorem MaxFamily.of_cuts [IsFiniteMeasure Q] (h : MaxFamily Q ℱ S)
    (hu : FiniteEnergy Q p.1) (hm : Process ℱ p.2)
    (ha : ∀ x, ∀ᶠ n in atTop, x ∈ A n) (hp : ∀ n, Ito.cut 0 (A n) p ∈ S) :
    p ∈ S := by
  refine h.limit_pair hp hu (fun T ht => ?_) hm ?_
  · conv_rhs => rw [← integral_zero (α := ℝ × Ω) (G := ℝ) (μ := window Q 0 T)]
    refine tendsto_integral_of_dominated_convergence
      (F := fun n w => ‖(Ito.cut 0 (A n) p).1 w - p.1 w‖^2) (energy p.1)
      (fun n => (((h.sound (hp n)).field.sub hu).integrable T ht).aestronglyMeasurable)
      (hu.integrable T ht) ?_ ?_
    · intro n
      filter_upwards with w
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      simpa only [indicator_univ] using
        indicator_diff (Ioi 0 ×ˢ A n) univ p.1 w
    filter_upwards [window_time Q 0 T] with w hw
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [ha w.2] with n hn
    change (0 : ℝ) = ‖(Ito.cut 0 (A n) p).1 w - p.1 w‖^2
    rw [show (Ito.cut 0 (A n) p).1 w = p.1 w from cut_field_on p hn hw.1]
    simp
  intro t ht
  filter_upwards with x
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [ha x] with n hn
  rw [cut_process_on p hn ht,hm.zero,sub_zero]

end FengWangKac.Ito
