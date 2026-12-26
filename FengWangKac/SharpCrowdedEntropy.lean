import FengWangKac.SharpCrowdedMoment

/-!
# Concentration estimate for crowded ranges

On an energy shell the expected total energy of the exceptional labels
is controlled by the unnormalized entropy plus a universal additive term.
The constants use only one exponential energy moment of the reference.
-/

noncomputable section
open MeasureTheory Real Finset

namespace FengWangKac.Sharp

variable {f : Velocity → ℝ} {N : ℕ} {c M b D K : ℝ} {F : Configuration N → ℝ}

theorem crowded_integrable (h : EntropyPair F (tensorDensity f))
    (hs : Function.support F ⊆ lowEnergy K N) (D : ℝ) :
    Integrable (fun V => crowdedEnergy D V * F V) := by
  refine (h.integrable_left.const_mul (K * N)).mono'
    ((measurable_crowdedEnergy D).aestronglyMeasurable.mul
      h.integrable_left.aestronglyMeasurable) ?_
  filter_upwards [h.nonneg] with V hv
  by_cases hz : F V = 0
  · simp [hz]
  rw [Real.norm_of_nonneg (mul_nonneg (crowdedEnergy_nonneg D V) hv)]
  exact mul_le_mul_of_nonneg_right ((crowdedEnergy_le D V).trans (hs hz)) hv

theorem crowded_estimate (hb : 0 < b) (hc : 6*b ≤ c) (hD : (1 + 4/(3*b)) * M ≤ b * D)
    (e : ExponentialEnergy f c M) (hp : ∀ v, 0 < f v) (hN : 0 < N)
    (h : EntropyPair F (tensorDensity f)) (hs : Function.support F ⊆ lowEnergy K N) :
    b * (∫ V, crowdedEnergy D V * F V) ≤
      N * normalizedEntropy F (tensorDensity f) + seriesBound b := by
  obtain ⟨hi,hd⟩ := crowd_moment hb hc hD e hp N K
  have he : (fun V => crowdTest K D b V * F V) =
      (fun V => b * (crowdedEnergy D V * F V)) := by
    funext V
    by_cases hv : F V = 0
    · simp [hv]
    rw [crowdTest,Set.indicator_of_mem (hs hv),mul_assoc]
  have hu : Integrable (fun V => crowdTest K D b V * F V) := by
    rw [he]
    exact (crowded_integrable h hs D).const_mul _
  have hh := h.donsker_varadhan hN hu hi
  rw [he,integral_const_mul] at hh
  refine hh.trans (add_le_add le_rfl (le_trans ?_ hd))
  have hpos : 0 < ∫ V : Configuration N, exp (crowdTest K D b V) * tensorDensity f V := by
    apply lt_of_lt_of_le (b := ∫ V : Configuration N, tensorDensity f V)
    · rw [tensorDensity_mass_one e.mass]
      norm_num
    refine integral_mono h.integrable_right hi fun V => le_mul_of_one_le_left
      (tensorDensity_pos hp V).le (one_le_exp_iff.mpr ?_)
    exact Set.indicator_nonneg (fun V _ => mul_nonneg hb.le (crowdedEnergy_nonneg _ _)) V
  exact (log_le_sub_one_of_pos hpos).trans (sub_le_self _ zero_le_one)

end FengWangKac.Sharp
