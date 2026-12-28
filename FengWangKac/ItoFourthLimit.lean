import FengWangKac.ItoFourthPeak

/-! # A fourth moment inequality independent of the test frequency -/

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

omit [BorelSpace E] [SecondCountableTopology E]

theorem Family.fourth_bound [IsFiniteMeasure Q] (h : Family Q ℱ S) (hp : p ∈ S)
    (hz : p.2 s = 0) (hs : 0 ≤ s) (hst : s ≤ t)
    (hi : Integrable (fun w => ‖p.1 w‖^4) (window Q s t)) :
    Integrable (fun x => (p.2 t x)^4) Q ∧
      (∫ x, (p.2 t x)^4 ∂Q) ≤ 36 * (t-s) * (∫ w, ‖p.1 w‖^4 ∂window Q s t) := by
  rcases hst.eq_or_lt with rfl|hlt
  · simp [hz]
  let A := 36 * (t-s) * (∫ w, ‖p.1 w‖^4 ∂window Q s t)
  have ha : 0 ≤ A := mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hlt.le))
    (integral_nonneg fun _ => by positivity)
  have he : liminf (fun n => ENNReal.ofReal (fourthMean Q p.2 (frequency n) t)) atTop ≤
      ENNReal.ofReal A :=
    liminf_le_of_frequently_le' (Eventually.of_forall fun n =>
      ENNReal.ofReal_le_ofReal (h.probe_bound hp hz hs hlt (frequency_pos n) hi)).frequently
  obtain ⟨hi',hb⟩ := KacDiagonal.fatou_limit
    (fun n => h.sineFourth_integrable hp (frequency_pos n) t)
    (fun _ => ae_of_all _ fun _ => sq_nonneg _)
    (Y := fun x => (p.2 t x)^4) (ae_of_all _ fun x => sineFourth_limit _)
    (he.trans_lt ENNReal.ofReal_lt_top)
  exact ⟨hi',(ENNReal.ofReal_le_ofReal_iff ha).mp (hb.trans he)⟩

end FengWangKac.Ito
