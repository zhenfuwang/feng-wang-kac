import FengWangKac.KacProcessWeightedLimit

/-! # Testing a balance with every bounded function of a smaller sigma algebra -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace FengWangKac.KacProcess

variable {Ω : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] {Q : Measure Ω}
variable {s t c B C : ℝ} {u v u' v' H : Ω → ℝ} {d e : ℝ → Ω → ℝ}
variable {A : Set Ω}

theorem weighted_of_events (hm : m ≤ m₀) (hst : s ≤ t)
    (h : ∀ A : Set Ω, MeasurableSet[m] A → Balance (Q.restrict A) s t u v d)
    (hd : ∀ r ∈ Icc s t, (∫ x, ‖d r x‖ ∂Q) ≤ C)
    (hH : Measurable[m] H) (hb : ∀ x, |H x| ≤ B) :
    Weighted Q s t u v d H := by
  have hu : Balance Q s t u v d := by simpa using h univ .univ
  refine @bounded_induction Ω m _ _ (Weighted Q s t u v d) ?_ ?_ ?_ hH hb
  · intro A ha c
    have he (g : Ω → ℝ) : (fun x => g x * A.indicator (fun _ => c) x) =
        fun x => A.indicator g x * c := by
      funext x
      by_cases hx : x ∈ A <;> simp [hx]
    unfold Weighted
    rw [he u,he v,show (fun r x => d r x * A.indicator (fun _ => c) x) =
      (fun r x => A.indicator (d r) x * c) from funext (fun r => he (d r))]
    exact ((h A ha).restrict (hm A ha)).mul c
  · intro f g hf hg
    unfold Weighted at *
    simp only [mul_add]
    exact hf.add hg hst
  · intro f b hf hb' hl
    exact Weighted.limit hu hst hd hf hb' hl

end FengWangKac.KacProcess
