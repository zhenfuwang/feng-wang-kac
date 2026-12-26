import FengWangKac.MomentEntropyDecayInterpolation
import FengWangKac.MomentEntropyDecayAlgebra

/-!
# Quadratic entropy relaxation from linear moment growth

The algebraic estimate bounds the derivative of the entropy weighted
by (1+t)^3. Subtracting a linear function makes the difference
nonincreasing on the whole half-line, including the initial endpoint.
-/

noncomputable section
open Real Set

namespace FengWangKac

namespace MomentEntropyDecay

variable {H D : ℝ → ℝ} {K H₀ : ℝ}

private theorem weighted_derivative {t : ℝ} (hd : HasDerivAt H (-D t) t) (K : ℝ) :
    HasDerivAt (fun x => (1 + x)^3 * H x - K * x)
      ((1 + t)^2 * (3 * H t - (1 + t) * D t) - K) t := by
  have ha := (((hasDerivAt_id' t).const_add (1 : ℝ)).pow 3).mul hd
  convert ha.sub ((hasDerivAt_id' t).const_mul K) using 1
  simp only [Pi.pow_apply]
  ring

theorem comparison (hK : 0 < K) (hc : ContinuousOn H (Ici 0))
    (hd : ∀ t, 0 < t → HasDerivAt H (-D t) t) (hi : H 0 ≤ H₀)
    (hb : ∀ t, 0 < t → (1 + t)^2 * (3 * H t - (1 + t) * D t) ≤ K) :
    ∀ t, 0 ≤ t → H t ≤ (|H₀| + K) / (1 + t) ^ 2 := by
  have ha : AntitoneOn (fun x => (1 + x)^3 * H x - K * x) (Ici 0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun t => (1 + t)^2 * (3 * H t - (1 + t) * D t) - K) (convex_Ici _)
    · exact ((((continuous_const.add continuous_id').pow 3).continuousOn).mul hc).sub
        (continuous_const.mul continuous_id').continuousOn
    · intro t ht
      rw [interior_Ici] at ht
      exact (weighted_derivative (hd t ht) K).hasDerivWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      exact sub_nonpos.mpr (hb _ ht)
  intro t ht
  have hx := ha left_mem_Ici ht ht
  simp only [add_zero,one_pow,one_mul,mul_zero,sub_zero] at hx
  have hs : 0 < 1 + t := by positivity
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hs
  have he := mul_nonneg (abs_nonneg H₀) ht
  linarith only [hx,hi,le_abs_self H₀,he,hK]

end MomentEntropyDecay

/-- The constant depends only on the entropy bound at time zero, the
coercivity constant and the linear growth constant for the high moment. -/
theorem moment_entropy_decay (H₀ : ℝ) {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    ∃ C > (0 : ℝ), ∀ H D M N : ℝ → ℝ,
      ContinuousOn H (Ici 0) →
      (∀ t, 0 < t → HasDerivAt H (-D t) t) →
      (∀ t, 0 < t → 0 ≤ D t) →
      H 0 ≤ H₀ →
      (∀ t, 0 < t → 1 ≤ M t) →
      (∀ t, 0 < t → M t ^ 20 ≤ N t) →
      (∀ t, 0 < t → N t ≤ B * (1 + t)) →
      (∀ t, 0 < t → ∀ R : ℝ, 1 ≤ R → H t ≤
        A * R ^ 5 * M t ^ 2 * D t + A / R ^ 98 * (1 + N t)) →
      ∀ t, 0 ≤ t → H t ≤ C / (1 + t) ^ 2 := by
  have hk := MomentEntropyDecay.rate_pos hA hB H₀
  refine ⟨|H₀| + MomentEntropyDecay.rate A B H₀, by positivity, ?_⟩
  intro H D M N hc hd hp hi _ hm hn he
  have ha : AntitoneOn H (Ici 0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t => -D t) (convex_Ici _) hc
    · intro t ht
      rw [interior_Ici] at ht
      exact (hd t ht).hasDerivWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      exact neg_nonpos.mpr (hp t ht)
  refine MomentEntropyDecay.comparison hk hc hd hi fun t ht => ?_
  exact MomentEntropyDecay.estimate hA hB (le_add_of_nonneg_right ht.le)
    ((ha left_mem_Ici ht.le ht.le).trans hi) (hp t ht) (hm t ht) (hn t ht) (he t ht)

end FengWangKac
