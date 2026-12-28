import FengWangKac.ItoIndependentPhase

/-! # Adapted real processes anchored at zero -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Ito

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {Q : Measure Ω}
  {s t r a b T c A B : ℝ} {D : Set Ω}
variable {ℱ : Filtration ℝ mΩ} {M L : ℝ → Ω → ℝ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] {u v : ℝ × Ω → E}

structure Process (ℱ : Filtration ℝ mΩ) (M : ℝ → Ω → ℝ) : Prop where
  joint : Measurable (Function.uncurry M)
  adapted : ∀ t, 0 ≤ t → Measurable[ℱ t] (M t)
  zero : ∀ x, M 0 x = 0

namespace Process

theorem measurable (h : Process ℱ M) (t : ℝ) : Measurable (M t) :=
  h.joint.comp (measurable_const.prodMk measurable_id)

theorem phase (h : Process ℱ M) : Observable ℱ (wave M) :=
  wave_observable h.joint h.adapted

theorem origin (ℱ : Filtration ℝ mΩ) : Process ℱ 0 :=
  ⟨measurable_const,fun _ _ => measurable_const,fun _ => rfl⟩

theorem add (h : Process ℱ M) (g : Process ℱ L) : Process ℱ (M + L) := by
  refine ⟨h.joint.add g.joint,fun t ht => (h.adapted t ht).add (g.adapted t ht),?_⟩
  intro x
  simp only [Pi.add_apply,h.zero,g.zero,add_zero]

theorem smul (h : Process ℱ M) (c : ℝ) : Process ℱ (c • M) := by
  refine ⟨measurable_const.mul h.joint,fun t ht => measurable_const.mul (h.adapted t ht),?_⟩
  intro x
  simp only [Pi.smul_apply,h.zero,smul_zero]

theorem sub (h : Process ℱ M) (g : Process ℱ L) : Process ℱ (M - L) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using h.add (g.smul (-1))

end Process

end FengWangKac.Ito
