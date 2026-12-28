import FengWangKac.ItoLinearNoise

/-! # The conditional joint characteristic function of the noise increments -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Ito

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {Q : Measure Ω}
  {s t r a b T c A B : ℝ} {D : Set Ω}
variable {ℱ : Filtration ℝ mΩ} {M L : ℝ → Ω → ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] {u v : ℝ × Ω → E}
variable {S R : Space Ω E} {p q : Pair Ω E}
variable {ι : Type*} [Fintype ι] {U : ι → ℝ × Ω → E} {W : ι → ℝ → Ω → ℝ}
  {H : Ω → ℂ}

variable [IsFiniteMeasure Q]
omit [BorelSpace E] [SecondCountableTopology E]

theorem Family.joint_phase (h : Family Q ℱ S) (hp : ∀ i, (U i,W i) ∈ S)
    (ho : OrthonormalField Q U) (hs : 0 ≤ s) (hst : s ≤ t) (hh : Weight ℱ s H)
    (a : ι → ℝ) :
    (∫ x, H x * phase (∑ i, a i * stepVector W s t x i) ∂Q) =
      (∫ x, H x ∂Q) * Complex.exp ((t - s : ℝ) * (-((∑ i, (a i)^2 : ℝ) : ℂ) / 2)) := by
  have he := (h (linear_member hp a)).increment (fun _ ht => ho.square a ht) hs hst hh
  simpa only [stepVector,mul_sub,Finset.sum_sub_distrib] using he

theorem Family.event_phase (h : Family Q ℱ S) (hp : ∀ i, (U i,W i) ∈ S)
    (ho : OrthonormalField Q U) (hs : 0 ≤ s) (hst : s ≤ t) (hd : MeasurableSet[ℱ s] D)
    (a : ι → ℝ) :
    (∫ x in D, phase (∑ i, a i * stepVector W s t x i) ∂Q) =
      (Q.real D : ℂ) * Complex.exp ((t - s : ℝ) * (-((∑ i, (a i)^2 : ℝ) : ℂ) / 2)) := by
  have he := h.joint_phase hp ho hs hst ((Weight.const ℱ s 1).indicator hd) a
  have hm := ℱ.le s _ hd
  rw [integral_indicator hm,setIntegral_const,Complex.real_smul,mul_one] at he
  refine Eq.trans ?_ he
  rw [← integral_indicator hm]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ D <;> simp [hx]

end FengWangKac.Ito
