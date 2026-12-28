import FengWangKac.ItoBlock

/-! # Local energy of joint independent noise fields -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Ito

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {Q : Measure Ω}
  {s t r a b T c A B : ℝ} {D : Set Ω}
variable {ℱ : Filtration ℝ mΩ} {H G : Ω → ℂ} {Y Z : ℝ → Ω → ℂ} {u v : ℝ × Ω → ℂ}
variable {Ξ : Type*} [mΞ : MeasurableSpace Ξ] {R : Measure Ξ}
  {𝒢 : Filtration ℝ mΞ} {U : ℝ → Ξ → ℂ} {d : ℝ × Ξ → ℂ}
  {K : Ω × Ξ → ℂ}
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {p p' : Pair Ω (EuclideanSpace ℝ ι)} {q q' : Pair Ξ (EuclideanSpace ℝ κ)}

def combine (p : Pair Ω (EuclideanSpace ℝ ι)) (q : Pair Ξ (EuclideanSpace ℝ κ)) :
    Pair (Ω × Ξ) (EuclideanSpace ℝ (ι ⊕ κ)) :=
  (fun w => block (p.1 (w.1,w.2.1)) (q.1 (w.1,w.2.2)),fun t x => p.2 t x.1 + q.2 t x.2)

variable [IsFiniteMeasure Q] [IsFiniteMeasure R]

theorem Local.lift_left {f : ℝ × Ω → ℝ} (h : Local Q f) (R : Measure Ξ) [IsFiniteMeasure R] :
    Local (Q.prod R) (fun w => f (w.1,w.2.1)) := by
  intro T ht
  exact (measurePreserving_prodAssoc _ _ _).symm.integrable_comp_of_integrable
    ((h T ht).comp_fst R)

theorem Local.lift_right {g : ℝ × Ξ → ℝ} (h : Local R g) (Q : Measure Ω) [IsFiniteMeasure Q] :
    Local (Q.prod R) (fun w => g (w.1,w.2.2)) :=
  fun T ht => (swap_window Q R 0 T).integrable_comp_of_integrable (h.lift_left Q T ht)

omit mΩ mΞ in
theorem combined_energy (p : Pair Ω (EuclideanSpace ℝ ι)) (q : Pair Ξ (EuclideanSpace ℝ κ)) :
    energy (combine p q).1 =
      fun w => energy p.1 (w.1,w.2.1) + energy q.1 (w.1,w.2.2) :=
  funext fun _ => block_norm _ _

theorem FiniteEnergy.combine (hp : FiniteEnergy Q p.1) (hq : FiniteEnergy R q.1) :
    FiniteEnergy (Q.prod R) (Ito.combine p q).1 := by
  refine ⟨block_continuous.measurable.comp
    ((hp.measurable.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
     (hq.measurable.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))),?_⟩
  rw [combined_energy]
  exact (hp.integrable.lift_left R).add (hq.integrable.lift_right Q)

end FengWangKac.Ito
