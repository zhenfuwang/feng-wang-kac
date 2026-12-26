import FengWangKac.ShortTailTensor

/-!
# Polynomial moments on the high branch

The spare exponential weight on the high branch controls arbitrary
fixed polynomial powers of every particle velocity with no factor
depending on the number of particles.
-/

noncomputable section
open MeasureTheory Real

namespace FengWangKac.ShortTail

variable {N : ℕ} {L : ℝ} {G : Configuration N → ℝ}

def Dominated (L : ℝ) (G : Configuration N → ℝ) : Prop :=
  ∀ᵐ V ∂volume, 0 ≤ G V ∧ exp (energyTilt L * energy V) * G V ≤
      exp (-2 * (N:ℝ)) * tensorDensity (reference L) V

theorem Dominated.plain (h : Dominated L G) (hL : 0 < L) :
    ∀ᵐ V ∂volume, G V ≤ exp (-2 * (N:ℝ)) * tensorDensity (reference L) V := by
  filter_upwards [h] with V hv
  exact (le_mul_of_one_le_left hv.1 (one_le_exp_iff.mpr (mul_nonneg (tilt_pos hL).le
    ((Nat.cast_nonneg N).trans (energy_ge_count V))))).trans hv.2

theorem Dominated.weighted (h : Dominated L G) (hL : 0 < L)
    (hi : Integrable G) :
    Integrable (fun V => exp (energyTilt L * energy V) * G V) ∧
      (∫ V, exp (energyTilt L * energy V) * G V) ≤ exp (-2 * (N:ℝ)) := by
  have hm := (tensorDensity_integrable (N := N) (reference_integrable hL)).const_mul
    (exp (-2 * (N:ℝ)))
  have hj : Integrable (fun V => exp (energyTilt L * energy V) * G V) := by
    refine hm.mono' ((continuous_const.mul continuous_energy).rexp.aestronglyMeasurable.mul
      hi.aestronglyMeasurable) ?_
    filter_upwards [h] with V hv
    rw [Real.norm_of_nonneg (mul_nonneg (exp_pos _).le hv.1)]
    exact hv.2
  refine ⟨hj,(integral_mono_ae hj hm (h.mono fun _ hv => hv.2)).trans_eq ?_⟩
  rw [integral_const_mul,tensorDensity_mass_one (reference_mass hL),mul_one]

theorem bracket_le_exp (hL : 0 < L) {m : ℕ} (hm : 0 < m)
    (V : Configuration N) (i : Fin N) :
    bracket (V i) ^ m ≤ ((m:ℝ) / energyTilt L) ^ m * exp (energyTilt L * energy V) := by
  have ht := tilt_pos hL
  have he : bracket (V i) ≤ energy V := by
    refine (le_self_pow₀ (bracket_ge_one (V i)) (by decide : (2 : ℕ) ≠ 0)).trans ?_
    exact Finset.single_le_sum (f := fun j => bracket (V j) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  let x := energyTilt L * energy V / m
  have h : bracket (V i) ≤ (m:ℝ) / energyTilt L * exp x := by
    refine he.trans ?_
    calc
      energy V = (m:ℝ) / energyTilt L * x := by unfold x; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)) (by positivity)
  have hh := pow_le_pow_left₀ (bracket_pos _).le h m
  rw [mul_pow,← exp_nat_mul,show (m:ℝ) * x = energyTilt L * energy V by unfold x; field_simp] at hh
  exact hh

theorem Dominated.moment (h : Dominated L G) (hL : 0 < L) (hi : Integrable G)
    {m : ℕ} (hm : 0 < m) (i : Fin N) :
    Integrable (fun V => bracket (V i) ^ m * G V) ∧
      (∫ V, bracket (V i) ^ m * G V) ≤ ((m:ℝ) / energyTilt L) ^ m * exp (-2 * (N:ℝ)) := by
  have ht := tilt_pos hL
  obtain ⟨hw,hb⟩ := h.weighted hL hi
  let A := ((m:ℝ) / energyTilt L) ^ m
  have hA : 0 < A := by unfold A; positivity
  have he : ∀ᵐ V ∂volume, bracket (V i) ^ m * G V ≤ A * (exp (energyTilt L * energy V) * G V) := by
    filter_upwards [h] with V hv
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (bracket_le_exp hL hm V i) hv.1
  have hj : Integrable (fun V => bracket (V i) ^ m * G V) := by
    have hc : Continuous (fun V : Configuration N => bracket (V i) ^ m) :=
      by unfold bracket; fun_prop
    refine (hw.const_mul A).mono' (hc.aestronglyMeasurable.mul hi.aestronglyMeasurable) ?_
    filter_upwards [h,he] with V hv hv'
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (bracket_pos _).le _) hv.1)]
    exact hv'
  refine ⟨hj,(integral_mono_ae hj (hw.const_mul A) he).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hb hA.le

end FengWangKac.ShortTail
