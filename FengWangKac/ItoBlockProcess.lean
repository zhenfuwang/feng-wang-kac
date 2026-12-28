import FengWangKac.ItoBlockField

/-! # Adapted sums on product filtrations -/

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

variable {M : ℝ → Ω → ℝ} {L : ℝ → Ξ → ℝ}

theorem Process.lift_left (h : Process ℱ M) (𝒢 : Filtration ℝ mΞ) :
    Process (Ito.joint ℱ 𝒢) (fun t x => M t x.1) :=
  ⟨h.joint.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)),
    fun t ht => (h.adapted t ht).comp (@measurable_fst Ω Ξ (ℱ t) (𝒢 t)),fun _ => h.zero _⟩

theorem Process.lift_right (h : Process 𝒢 L) (ℱ : Filtration ℝ mΩ) :
    Process (Ito.joint ℱ 𝒢) (fun t x => L t x.2) :=
  ⟨h.joint.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)),
    fun t ht => (h.adapted t ht).comp (@measurable_snd Ω Ξ (ℱ t) (𝒢 t)),fun _ => h.zero _⟩

omit [Fintype ι] [Fintype κ] in
theorem Process.combine (hp : Process ℱ p.2) (hq : Process 𝒢 q.2) :
    Process (Ito.joint ℱ 𝒢) (Ito.combine p q).2 :=
  (hp.lift_left 𝒢).add (hq.lift_right ℱ)

end FengWangKac.Ito
