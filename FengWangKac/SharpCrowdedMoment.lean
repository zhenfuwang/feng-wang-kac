import FengWangKac.SharpCrowdedTilt

/-!
# Entropy cost of exceptional labels

Only the energy in the crowded velocity ranges is charged. Under the
product reference the sum of the exponential costs of all levels is
bounded by a geometric series independent of the particle count.
-/

noncomputable section
open MeasureTheory Real Finset
open scoped Classical

namespace FengWangKac.Sharp

variable {f : Velocity → ℝ} {N : ℕ} {c M b D K : ℝ} {F : Configuration N → ℝ}

def crowdTest (K D b : ℝ) : Configuration N → ℝ :=
  (lowEnergy K N).indicator (fun V => b * crowdedEnergy D V)

theorem crowdTest_bound (hb : 0 < b) (D K : ℝ) (V : Configuration N) :
    exp (crowdTest K D b V) ≤ 1 +
      ∑ m ∈ range (⌊K*N⌋₊ + 1), exp (levelCost D b m V) := by
  have hp : 0 ≤ ∑ m ∈ range (⌊K*N⌋₊ + 1), exp (levelCost D b m V) :=
    sum_nonneg fun _ _ => (exp_pos _).le
  by_cases hs : V ∈ lowEnergy K N
  · rw [crowdTest,Set.indicator_of_mem hs]
    by_cases he : ∃ i, crowded D V i
    · obtain ⟨m,hm,hc⟩ := level_witness hb hs he
      exact le_add_of_nonneg_of_le zero_le_one ((exp_le_exp.mpr hc).trans
        (single_le_sum (f := fun j => exp (levelCost D b j V)) (fun j _ => (exp_pos _).le) hm))
    push Not at he
    simp [crowdedEnergy,he,hp]
  rw [crowdTest, Set.indicator_of_notMem hs, exp_zero]
  exact le_add_of_nonneg_right hp

def seriesBound (b : ℝ) := 1 + 1 / (1 - exp (-b))

theorem crowd_moment (hb : 0 < b) (hc : 6*b ≤ c) (hD : (1 + 4/(3*b)) * M ≤ b * D)
    (e : ExponentialEnergy f c M) (hp : ∀ v, 0 < f v) (N : ℕ) (K : ℝ) :
    Integrable (fun V : Configuration N => exp (crowdTest K D b V) * tensorDensity f V) ∧
    (∫ V : Configuration N, exp (crowdTest K D b V) * tensorDensity f V) ≤ seriesBound b := by
  let n := ⌊K*N⌋₊ + 1
  let G := tensorDensity (N := N) f
  let u (m : ℕ) (V : Configuration N) := exp (levelCost D b m V) * G V
  have hi : Integrable G := tensorDensity_integrable e.density_integrable
  have ht (m : ℕ) (_ : m ∈ range n) : Integrable (u m) := (level_integral hb hc hD e m N).1
  have hu := integrable_finset_sum _ ht
  have ha (V : Configuration N) : exp (crowdTest K D b V) * G V ≤
      (G + fun W => ∑ m ∈ range n, u m W) V := by
    have h := mul_le_mul_of_nonneg_right (crowdTest_bound hb D K V) (tensorDensity_pos hp V).le
    rw [add_mul,one_mul,sum_mul] at h
    exact h
  have hm : Measurable (crowdTest (N := N) K D b) :=
    (measurable_const.mul (measurable_crowdedEnergy D)).indicator measurableSet_lowEnergy
  have hz : Integrable (fun V => exp (crowdTest K D b V) * G V) := by
    refine (hi.add hu).mono' (hm.exp.aestronglyMeasurable.mul hi.aestronglyMeasurable) ?_
    refine ae_of_all _ fun V => ?_
    rw [Real.norm_of_nonneg (mul_nonneg (exp_pos _).le (tensorDensity_pos hp V).le)]
    exact ha V
  refine ⟨hz,(integral_mono hz (hi.add hu) ha).trans ?_⟩
  rw [integral_add' hi hu,integral_finset_sum _ ht,
    show (∫ V, G V) = 1 from tensorDensity_mass_one e.mass]
  refine add_le_add le_rfl (le_trans (sum_le_sum (s := range n) fun m _ =>
    (level_integral hb hc hD e m N).2) ?_)
  have hr : exp (-b) < 1 := exp_lt_one_iff.mpr (neg_lt_zero.mpr hb)
  rw [le_div_iff₀ (sub_pos.mpr hr)]
  linarith only [geom_sum_mul (exp (-b)) n,pow_nonneg (exp_pos (-b)).le n]

end FengWangKac.Sharp
