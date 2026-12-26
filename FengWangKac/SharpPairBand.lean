import FengWangKac.SharpPairOrdinary

/-!
# Dyadic entropy band bounds

Below sixteen the clipped test controls entropy. On subsequent bands
the large test controls mass and the logarithm costs a linear factor
in the band number.
-/

noncomputable section
open MeasureTheory Real Set
open scoped Classical
namespace FengWangKac.Sharp.Pair

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
  {a : α → ℝ} {b : α × α → ℝ} {m A θ : ℝ}


def strip (a : α → ℝ) (b : α × α → ℝ) (j : ℕ) :=
  box a ∩ {z | b z ≤ (2:ℝ)^(j+4)}

def decay (θ : ℝ) (j : ℕ) := ((j:ℝ)+1) * ((2:ℝ)^θ)⁻¹ ^ j

namespace Data

omit [IsProbabilityMeasure μ] in
theorem meas_strip (d : Data μ a b m A θ) (j : ℕ) : MeasurableSet (strip a b j) :=
  d.meas_box.inter (measurableSet_le d.meas_b measurable_const)

private theorem integrate_probe (d : Data μ a b m A θ) {g : α × α → ℝ}
    {L B : ℝ} {S : Set (α × α)} (p : Probe a b g L) (hS : MeasurableSet S)
    (hB : 0 ≤ B) (he : ∀ z ∈ S, info a b z ≤ B * excess a b g z) :
    m^2 * (∫ z in S, info a b z ∂μ.prod μ) ≤ B * (16000000*A^4) / L^θ := by
  have hi := (p.integrable d).const_mul B
  have hh := (setIntegral_mono_on d.int_info.integrableOn hi.integrableOn hS he).trans
    (setIntegral_le_integral hi (ae_of_all _ (fun z => mul_nonneg hB (p.pos z))))
  rw [integral_const_mul] at hh
  refine (mul_le_mul_of_nonneg_left hh (sq_nonneg m)).trans ?_
  rw [mul_left_comm, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left
    ((le_div_iff₀ (Real.rpow_pos_of_pos (zero_lt_one.trans_le p.scale) θ)).mpr
      (p.effective d)) hB

theorem first_strip (d : Data μ a b m A θ) :
    m^2 * (∫ z in strip a b 0, info a b z ∂μ.prod μ) ≤ 1024000000*A^4 := by
  apply le_trans (d.integrate_probe d.probe_clip (d.meas_strip 0) (by norm_num : (0:ℝ) ≤ 64) ?_)
  · rw [one_rpow,div_one]; exact le_of_eq (by ring)
  intro z hz
  obtain ⟨h₁,h₂⟩ := mem_box.mp hz.1
  have ht : b z ≤ 16 := by
    have hh : b z ≤ (2:ℝ)^(0+4) := hz.2
    norm_num at hh
    exact hh
  rw [excess,clipped,indicator_of_mem hz.1,mul_comm (clip _)]
  exact ordinary_small (d.nonneg_b z) ht h₁ h₂

theorem next_strip (d : Data μ a b m A θ) (j : ℕ) :
    m^2 * (∫ z in strip a b (j+1) \ strip a b j, info a b z ∂μ.prod μ) ≤
      480000000 * A^4 * decay θ j := by
  have hp := d.probe_large j
  have hS := (d.meas_strip (j+1)).diff (d.meas_strip j)
  apply le_trans (d.integrate_probe hp hS (by positivity : 0 ≤ 30*((j:ℝ)+1)) ?_)
  · unfold decay
    rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),mul_comm (↑j : ℝ),
      Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),inv_pow,div_eq_mul_inv]
    exact le_of_eq (by ring)
  intro z hz
  obtain ⟨hx,hy⟩ := mem_box.mp hz.1.1
  have hlo : (2:ℝ)^(j+4) < b z := lt_of_not_ge (fun he => hz.2 ⟨hz.1.1,he⟩)
  have hhi : b z ≤ (2:ℝ)^((j+4)+1) := by
    rw [show j+4+1 = j+1+4 by omega]
    exact hz.1.2
  have h₁₆ : 16 ≤ b z := by
    rw [pow_add] at hlo
    linarith only [hlo,one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n := j)]
  have hl := ordinary_band (j+4) h₁₆ hhi hx hy
  have hb : b z ≤ 2 * excess a b (large a b j) z := by
    rw [excess,large,indicator_of_mem (show z ∈ box a ∩ {z | (2:ℝ)^(j+4) < b z}
      from ⟨hz.1.1,hlo⟩),one_mul]
    linarith only [h₁₆,(ordinary_product hx hy).2]
  push_cast at hl
  unfold info
  linarith only [hl,mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 15*((j:ℝ)+1)),
    mul_nonneg (Nat.cast_nonneg j) (d.nonneg_b z)]

end Data
end FengWangKac.Sharp.Pair
