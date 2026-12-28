import FengWangKac.ItoFrequencyLimit

/-! # The stochastic integral isometry from the phase identities -/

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

variable [IsFiniteMeasure Q]
omit [BorelSpace E] [SecondCountableTopology E]

namespace Family

theorem square_integrable (h : Family Q ℱ S) (hp : p ∈ S) (ht : 0 ≤ t) :
    Integrable (fun x => (p.2 t x)^2) Q := by
  have hi := fun n => h.sine_integrable hp (frequency_pos n) t
  exact (KacDiagonal.time_limit hi (fun _ => ae_of_all _ fun _ => sq_nonneg _)
    (ae_of_all _ fun _ => sineSq_zero _) (h.sine_limit hp ht)).1

theorem isometry (h : Family Q ℱ S) (hp : p ∈ S) (ht : 0 ≤ t) :
    (∫ x, (p.2 t x)^2 ∂Q) = ∫ w, energy p.1 w ∂window Q 0 t := by
  refine tendsto_nhds_unique ?_ (h.sine_limit hp ht)
  refine tendsto_integral_of_dominated_convergence (fun x => (p.2 t x)^2)
    (fun n => (h.sine_integrable hp (frequency_pos n) t).aestronglyMeasurable)
    (h.square_integrable hp ht) ?_ (ae_of_all _ fun _ => sineSq_zero _)
  intro n
  filter_upwards with x
  rw [Real.norm_of_nonneg (show 0 ≤ sineSq (frequency n) (p.2 t x) from sq_nonneg _)]
  exact sineSq_le (frequency_pos _) _

theorem dist_isometry (h : Family Q ℱ S) (hp : p ∈ S) (hq : q ∈ S) (ht : 0 ≤ t) :
    (∫ x, (p.2 t x - q.2 t x)^2 ∂Q) = ∫ w, ‖p.1 w - q.1 w‖^2 ∂window Q 0 t :=
  h.isometry (S.sub_mem hp hq) ht

end Family

end FengWangKac.Ito
