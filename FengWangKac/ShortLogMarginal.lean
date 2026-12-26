import FengWangKac.ShortTailMarginal
import FengWangKac.ShortHeatEndpointFubini
import FengWangKac.ShortPairBasic
import FengWangKac.ShortLogSpatial

/-! # One-particle formulas on the high-energy branch -/

noncomputable section
open MeasureTheory Real Finset

namespace FengWangKac.ShortLog

open ShortHeat ShortTail

structure Samples {N : ℕ} (D : Configuration N → ℝ) (g : Fin N → Velocity → ℝ)
    (α κ : ℝ) : Prop where
  admissible : ∀ i, Admissible α (g i)
  marginal : ∀ i, Marginal D (fun V => V i) (fun x => κ * g i x)

variable {N : ℕ} {L α κ s t M : ℝ} {a : InitialBounds}
  {D : Configuration N → ℝ} {g : Fin N → Velocity → ℝ} {u : ℝ → Velocity → ℝ}

theorem samples (hL : 0 < L) :
    ∃ A > (0:ℝ), ∃ α > (0:ℝ), ∀ {N : ℕ} {D : Configuration N → ℝ},
      Dominated L D → Integrable D → 0 < (∫ V, D V) →
      ∃ g, Samples D g α (exp (-2*(N:ℝ))*A) := by
  obtain ⟨A,hA,β,hβ,he⟩ := ShortTail.marginal hL
  refine ⟨A,hA,β,hβ,?_⟩
  intro n G h hi hp
  choose ρ hm ha using he h hi hp
  let b := exp (-2*(n:ℝ))*A
  have hb : 0 < b := by unfold b; positivity
  refine ⟨fun i x => ρ i x / b,ha,fun i => ?_⟩
  change Marginal G _ (fun x => b * (ρ i x / b))
  simp only [← mul_div_assoc,mul_div_cancel_left₀ _ hb.ne']
  exact hm i

theorem flow_measurable {φ : Velocity → ℝ} (hm : Measurable φ) (s : ℝ) :
    Measurable (flow φ s) := by
  have hk : Continuous (kernel s) := by unfold kernel; fun_prop
  exact (hk.measurable.comp (measurable_fst.sub measurable_snd) |>.mul
    (hm.comp measurable_snd)).stronglyMeasurable.integral_prod_right' (ν := volume) |>.measurable

theorem Samples.integral (h : Samples D g α κ) (i : Fin N) (φ : Velocity → ℝ)
    (hm : Measurable φ) :
    (∫ V, φ (V i) * D V) = κ * ∫ v, φ v * g i v := by
  rw [(h.marginal i).integral φ hm,← integral_const_mul]
  simp_rw [mul_left_comm κ]

theorem Samples.sum (h : Samples D g α κ) (φ : Velocity → ℝ)
    (hm : Measurable φ) (hi : ∀ i, Integrable (fun v => φ v * g i v)) :
    (∫ V, (∑ i, φ (V i)) * D V) = κ * ∑ i, ∫ v, φ v * g i v := by
  have hj (i) : Integrable (fun V => φ (V i) * D V) := by
    rw [(h.marginal i).integrable_iff φ hm]
    simp_rw [mul_left_comm (φ _) κ]
    exact (hi i).const_mul _
  simp only [sum_mul,integral_finset_sum _ (fun i _ => hj i),h.integral _ _ hm,mul_sum]

theorem Samples.test (h : Samples D g α κ) (hα : 0 < α)
    (hu : LocalLandauInputs a u) (ht : 0 < t) (hs : 0 < s) :
    (∫ V, ShortPair.test (u t) s V * D V) = κ * ∑ i, pairing (u t) (g i) s := by
  obtain ⟨_,_,_,hm⟩ := growth hu ht
  have hb := hm t ht le_rfl
  have he (i) := flow_mul hα (h.admissible i) hs hb.log_diff.continuous.measurable hb.log
  refine (h.sum _ (flow_measurable hb.log_diff.continuous.measurable s)
    (fun i => (he i).2.1)).trans ?_
  exact congrArg (κ * ·) (sum_congr rfl fun i _ => (he i).2.2.symm)

theorem Samples.log (h : Samples D g α κ) (hα : 0 < α)
    (hu : LocalLandauInputs a u) (ht : 0 ≤ t) :
    (∫ V, logTensor (u t) V * D V) = κ * ∑ i, ∫ v, logDensity (u t) v * g i v := by
  obtain ⟨M,hM,hb,_⟩ := growth hu (show 0 < t+1 by linarith)
  have hl := hb t ht (by linarith)
  have hm : Measurable (logDensity (u t)) := (hu.continuous t ht).measurable.log
  have he (V : Configuration N) : logTensor (u t) V = ∑ i, logDensity (u t) (V i) :=
    Real.log_prod _ _ (fun i _ => (hu.pos t ht (V i)).ne')
  simp_rw [he]
  refine h.sum _ hm ?_
  intro i
  refine ((MomentGrowth.gaussian_power 2 1 hα).const_mul M).mono'
    (hm.mul (h.admissible i).measurable).aestronglyMeasurable ?_
  filter_upwards [(h.admissible i).bounds] with x hx
  rw [norm_mul,Real.norm_of_nonneg hx.1,one_mul,← mul_assoc]
  exact mul_le_mul (hl x) hx.2 hx.1 (by positivity)

theorem Samples.budget (h : Samples D g α κ) (hα : 0 < α) {f : Velocity → ℝ}
    (hf : Growth f M) (hs : 0 < s) (i : Fin N) :
    (∫ V, ShortPair.budget f s (V i) * D V) = κ * ∫ v, cost f v * flow (g i) s v := by
  have hb (v) : ‖cost f v‖ ≤ M^2 * bracket v ^ 2 := by
    rw [Real.norm_of_nonneg (show 0 ≤ cost f v from
      div_nonneg (sq_nonneg _) (pow_pos (bracket_pos _) _).le)]
    exact (hf.cost_le v).trans (le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ (bracket_ge_one _)))
  rw [(flow_mul hα (h.admissible i) hs hf.cost_continuous.measurable hb).2.2]
  exact h.integral i _ (flow_measurable hf.cost_continuous.measurable s)

end FengWangKac.ShortLog
