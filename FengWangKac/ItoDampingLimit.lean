import FengWangKac.ItoPhaseLimit

/-! # Dominated convergence of the weighted phase generators -/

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

omit [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] mΩ in
theorem norm_damping (M : ℝ → Ω → ℝ) (u : ℝ × Ω → E) (w : ℝ × Ω) :
    ‖damping M (energy u) w‖ ≤ energy u w := by
  simp only [damping,wave,norm_mul,norm_phase,one_mul,norm_div,norm_neg,Complex.norm_real,
    Real.norm_eq_abs,energy,Complex.norm_ofNat]
  rw [abs_of_nonneg (sq_nonneg _)]
  linarith [sq_nonneg ‖u w‖]

theorem damping_limit [IsFiniteMeasure Q] {P : ℕ → Pair Ω E}
    (hp : ∀ n, Sound Q ℱ (P n)) (hu : FiniteEnergy Q u)
    (hf : Fast Q (fun n => (P n).1) u) (hm : Process ℱ M)
    (he : AtTimes Q (fun n => (P n).2) M)
    (hs : 0 ≤ s) (hst : s ≤ t) {H : Ω → ℂ} (hh : Weight ℱ s H) :
    Tendsto (fun n => ∫ w, H w.2 * damping (P n).2 (energy (P n).1) w ∂window Q s t)
      atTop (𝓝 (∫ w, H w.2 * damping M (energy u) w ∂window Q s t)) := by
  obtain ⟨g,hg,hc⟩ := hf.control (fun n => (hp n).field) hu (hs.trans hst)
  obtain ⟨B,hB⟩ := hh.bound
  have hi := window_mono Q hs (le_refl t)
  refine tendsto_integral_of_dominated_convergence (fun w => B * g w)
    (fun n => ((hh.local_mul (hp n).balance.rate).interval hs hst).aestronglyMeasurable)
    ((hg.mono_measure hi).const_mul B) ?_ ?_
  · intro n
    filter_upwards [ae_mono hi hc] with w hw
    rw [norm_mul]
    exact mul_le_mul (hB w.2) ((norm_damping _ _ _).trans (hw.2 n))
      (norm_nonneg _) ((norm_nonneg _).trans (hB w.2))
  filter_upwards [ae_mono hi hc,he.window_ae (fun n => (hp n).process) hm hs t] with w hw hx
  have hh' := (continuous_phase.tendsto _).comp hx
  have hz := (Complex.continuous_ofReal.tendsto _).comp (hw.1.norm.pow 2)
  exact (hh'.mul (hz.neg.div_const 2)).const_mul _

end FengWangKac.Ito
