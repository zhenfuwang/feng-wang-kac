import FengWangKac.ItoFourthLimit
import FengWangKac.ItoCutFamily

/-! # The fourth moment of an arbitrary stochastic increment -/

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

theorem MaxFamily.fourth_increment [IsFiniteMeasure Q] (h : MaxFamily Q ℱ S) (hp : p ∈ S)
    (hs : 0 ≤ s) (hst : s ≤ t)
    (hi : Integrable (fun w => ‖p.1 w‖^4) (window Q s t)) :
    Integrable (fun x => (p.2 t x - p.2 s x)^4) Q ∧
      (∫ x, (p.2 t x - p.2 s x)^4 ∂Q) ≤ 36 * (t-s) * (∫ w, ‖p.1 w‖^4 ∂window Q s t) := by
  let q := Ito.cut s univ p
  have hq : q ∈ S := h.cut hp hs MeasurableSet.univ
  have he : (fun w => ‖q.1 w‖^4) =ᵐ[window Q s t] (fun w => ‖p.1 w‖^4) := by
    filter_upwards [window_time Q s t] with w hw
    exact congrArg (fun y => ‖y‖^4) (cut_field_on p (mem_univ w.2) hw.1)
  have hg : q.2 t = fun x => p.2 t x - p.2 s x :=
    funext fun x => cut_process_on p (mem_univ x) hst
  have hx := h.1.fourth_bound hq (cut_before univ p le_rfl) hs hst (hi.congr he.symm)
  rw [hg,integral_congr_ae he] at hx
  exact hx

end FengWangKac.Ito
