import FengWangKac.ItoScalarEvolution

/-! # Characteristic identity for increments of a constant-energy field -/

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

variable {H : Ω → ℂ} [IsFiniteMeasure Q]

omit [NormedSpace ℝ E] [BorelSpace E] [SecondCountableTopology E] in
theorem Sound.increment (h : Sound Q ℱ p) (hc : ∀ T, 0 ≤ T →
    ∀ᵐ w ∂window Q 0 T, ‖p.1 w‖^2 = c) (hs : 0 ≤ s) (hst : s ≤ t) (hh : Weight ℱ s H) :
    (∫ x, H x * phase (p.2 t x - p.2 s x) ∂Q) =
      (∫ x, H x ∂Q) * Complex.exp ((t - s : ℝ) * (-(c:ℂ) / 2)) := by
  have hv : Balance Q ℱ (wave p.2) (fun w => wave p.2 w.1 w.2 * (-(c:ℂ) / 2)) := by
    refine h.balance.congr_rate fun T ht => ?_
    filter_upwards [hc T ht] with w hw
    simp only [damping,energy,hw]
  have hw : Weight ℱ s (fun x => phase (-(p.2 s x))) :=
    ⟨measurable_phase.comp (h.process.adapted s hs).neg,1,fun x => (norm_phase _).le⟩
  have he := hv.exponential hs hst (hh.mul hw)
  simp only [wave,mul_assoc,← phase_add,neg_add_cancel,phase_zero,mul_one] at he
  simpa only [sub_eq_neg_add] using he

end FengWangKac.Ito
