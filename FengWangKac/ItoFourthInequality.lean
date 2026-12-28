import FengWangKac.ItoWindowBound

/-! # An integrated inequality controlling a single fourth-moment probe -/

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
variable [IsFiniteMeasure Q]

theorem Family.probe_inequality (h : Family Q ℱ S) (hp : p ∈ S)
    (hz : p.2 s = 0) (hs : 0 ≤ s) (hsb : s ≤ b) (hr : 0 < r) (hc : 0 < c)
    (hi : Integrable (fun w => ‖p.1 w‖^4) (window Q s b))
    (hb : ∀ a ∈ Icc s b, fourthMean Q p.2 r a ≤ B) :
    fourthMean Q p.2 r b ≤ (2*c)⁻¹ * ((b-s)*B) +
      (18*c) * (∫ w, ‖p.1 w‖^4 ∂window Q s b) := by
  have hu := (h hp).process.sineFourth_window Q hr s b
  have he := window_upper hsb hu (B := B) (fun a ha => hb a (Ioc_subset_Icc_self ha))
  have hi₁ := hu.const_mul ((2*c)⁻¹)
  have hi₂ := hi.const_mul (18*c)
  rw [fourthMean,h.fourth_interval hp hz hs hsb hr]
  refine (integral_mono (((h hp).fourth_rate r).interval hs hsb)
    (hi₁.add hi₂) (fourthRate_le hr hc p)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add hi₁ hi₂,integral_const_mul,integral_const_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left he (by positivity)) le_rfl

end FengWangKac.Ito
