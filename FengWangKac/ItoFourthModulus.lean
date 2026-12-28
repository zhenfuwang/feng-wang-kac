import FengWangKac.ItoFourthIncrement
import FengWangKac.ItoUnitField
import FengWangKac.KacProcessFourthMoment

/-! # Integral continuity criterion from the fourth power of the integrand -/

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

def FourthEnergy (Q : Measure Ω) (u : ℝ × Ω → E) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ {s t : ℝ}, 0 ≤ s → s ≤ t →
    Integrable (fun w => ‖u w‖^4) (window Q s t) ∧
    (∫ w, ‖u w‖^4 ∂window Q s t) ≤ (t-s)*K

variable [IsFiniteMeasure Q] {f : ℝ × Ω → ℝ}

omit [BorelSpace E] [SecondCountableTopology E] [MeasurableSpace E] in
theorem FourthEnergy.product (hf : FourthEnergy Q f) (hu : UnitField Q u) :
    FourthEnergy Q (fun w => f w • u w) := by
  obtain ⟨K,hk,hb⟩ := hf
  refine ⟨K,hk,?_⟩
  intro s t hs hst
  have he : (fun w => ‖f w • u w‖^4) =ᵐ[window Q s t] fun w => ‖f w‖^4 := by
    filter_upwards [ae_mono (window_mono Q hs le_rfl) (hu t (hs.trans hst))] with w hw
    rw [norm_smul,hw,mul_one]
  rw [integral_congr_ae he]
  exact ⟨(hb hs hst).1.congr he.symm,(hb hs hst).2⟩

theorem MaxFamily.fourth_modulus (h : MaxFamily Q ℱ S) (hp : p ∈ S)
    (hf : FourthEnergy Q p.1) : KacProcess.FourthModulus Q p.2 := by
  obtain ⟨K,hk,hb⟩ := hf
  refine ⟨36*K,by positivity,?_⟩
  intro s t δ hs hst hd hd' ht
  obtain ⟨hi,hm⟩ := hb hs hst
  obtain ⟨hi',hm'⟩ := h.fourth_increment hp hs hst hi
  have hs' := sub_nonneg.mpr hst
  have ht' : t-s ≤ δ := ht.trans (pow_le_of_le_one hd.le hd' (by decide))
  refine ⟨hi',hm'.trans ?_⟩
  calc
    _ ≤ 36 * (t-s) * (δ*K) := mul_le_mul_of_nonneg_left
      (hm.trans (mul_le_mul_of_nonneg_right ht' hk)) (by positivity)
    _ = _ := by ring

end FengWangKac.Ito
