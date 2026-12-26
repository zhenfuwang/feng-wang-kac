import FengWangKac.ShortLogInterval

/-!
# A uniform estimate at a fixed positive heat scale

At the middle segment the Fisher cost is bounded by a constant times
one plus the reciprocal of the heat scale. Its time integral over a
segment of the same length is bounded independently of the scale.
-/

noncomputable section
open MeasureTheory Real Set

namespace FengWangKac.ShortLog
open ShortHeat

variable {u : ℝ → Velocity → ℝ} {g : Velocity → ℝ} {L α s T : ℝ}

theorem fisherCost_le (hg : Admissible α g) (hα : 0 < α)
    (hs : 0 < s) (ht : s ≤ T) :
    fisherCost g s ≤ factor s * massCost α (2*T) := by
  obtain ⟨hi,hb⟩ := fourth_bound hg hα (mul_pos zero_lt_two hs)
    (mul_le_mul_of_nonneg_left ht zero_lt_two.le)
  have he := integral_mono (hg.fisher_integrable hα hs) (hi.const_mul (factor s)) (fun v => by
    rw [weightedFisher_eq,mul_left_comm (factor s)]
    exact mul_le_mul_of_nonneg_left (hg.fisher_bound hs le_rfl v) (ShortHeat.weight_pos _).le)
  rw [integral_const_mul] at he
  exact he.trans (mul_le_mul_of_nonneg_left hb (factor_pos hs).le)

theorem fixed_scale (hL : 0 < L) (hα : 0 < α) (_hT : 0 < T) :
    ∃ c > (0:ℝ), ∃ B > (0:ℝ), ∀ {a : InitialBounds}, a.L₀ = L →
      ∀ u, LocalLandauInputs a u → ∀ g, Admissible α g → ∀ {s : ℝ}, 0 < s → s ≤ T →
      ∀ t, 0 < t → t ≤ 1/(64*π*L) →
      c * (∫ v, cost (u t) v * flow g s v) - B * (1+1/s) ≤
        ∫ v, rate (u t) g s 0 v := by
  obtain ⟨c,hc,C,hC,hl⟩ := uniform_lower hL
  have h₁ := massCost_nonneg α T
  have h₂ := massCost_nonneg α (2*T)
  have h₃ := spread_pos
  let B := 1 + massCost α T + 4 * spread * massCost α (2*T)
  have hB : 0 < B := by unfold B; positivity
  refine ⟨c,hc,C*B,by positivity,?_⟩
  intro a he u h g hg s hs ht r hr hr'
  obtain ⟨M,_,_,hm⟩ := growth h hr
  refine le_trans ?_ ((hm r hr le_rfl).integrated (hl he u h r hr hr')
    hg hα hs (show |(0:ℝ)| ≤ 1 by norm_num))
  rw [mul_assoc C]
  refine sub_le_sub le_rfl (mul_le_mul_of_nonneg_left ?_ hC.le)
  refine (add_le_add (fourth_bound hg hα hs ht).2 (fisherCost_le hg hα hs ht)).trans ?_
  have h₄ : 0 ≤ massCost α T * (1/s) := by positivity
  have h₅ : 0 ≤ spread * massCost α (2*T) := by positivity
  simp only [factor,B,massCost] at *
  simp only [div_eq_mul_inv] at *
  linarith only [h₄,h₅,inv_pos.mpr hs]

end FengWangKac.ShortLog
