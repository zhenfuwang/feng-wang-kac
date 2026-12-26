import FengWangKac.ShortMiddleTime
import FengWangKac.ShortMiddleBudget
import FengWangKac.ShortMiddleWeak
import FengWangKac.ShortPairIntegral

/-!
# The middle path in the short-time high-energy estimate

For particle time t between 0 and 3s the logarithmic test is evaluated
at time s + t/3, with heat time fixed at s. The generator costs one
third of the score term available from the logarithmic test. The time
interval has length 3s, so it also cancels the inverse heat time in
the remaining error.
-/

noncomputable section
open Real MeasureTheory Set

namespace FengWangKac.ShortMiddle

open ShortTail ShortPair

variable {T L c B : ℝ}

private theorem cost {s K : ℝ} (hs : 0 < s) (ht : s ≤ T) (hB : 0 < B) (N : ℕ) :
    (3 * (K / s * N * exp (-2 * (N:ℝ))) +
        B * N * exp (-2 * (N:ℝ)) * (1 + 1/s)) * s ≤
      (3*K+B*(T+1)) * N * exp (-2 * (N:ℝ)) := by
  have he : (3 * (K / s * N * exp (-2 * (N:ℝ))) +
        B * N * exp (-2 * (N:ℝ)) * (1 + 1/s)) * s =
      (3*K+B*(s+1)) * N * exp (-2 * (N:ℝ)) := by field_simp
  rw [he]
  gcongr

theorem middle (hT : 0 < T) (hL : 0 < L) (hc : 0 < c) (hB : 0 < B) :
    ∃ C > (0:ℝ), ∀ {a : InitialBounds}, a.L₀ = L → ∀ u, LocalLandauInputs a u →
      ∀ {N : ℕ}, 0 < N → ∀ {F : ℝ → Configuration N → ℝ}, IsWeakKacSolution F →
      F 0 =ᵐ[volume] tensorDensity (u 0) → ∀ {s : ℝ}, 0 < s → s ≤ T →
      TimeTest L u F s c B →
      (∫ V, test (u s) s V * branch L (F 0) V) ≤
        (∫ V, test (u (2*s)) s V * branch L (F (3*s)) V) +
          C * N * exp (-2 * (N:ℝ)) := by
  obtain ⟨K,hK,hgen⟩ := integrated_generator (c/3) T (by positivity) hT hL
  refine ⟨3*K+B*(T+1),by positivity,?_⟩
  intro a ha u hu N hn F hF h₀ s hs ht htime
  let D (t : ℝ) := branch L (F t)
  have hD : ParticlePath L D := by
    unfold D
    rw [← ha]
    exact branch_path hF hn hu.initial h₀
  let J (t θ : ℝ) := ∫ V, test (u θ) s V * D t V
  let Q (t θ : ℝ) := c * (∑ i, ∫ V, budget (u θ) s (V i) * D t V)
  refine le_trans (comparison (C := B * N * exp (-2 * (N:ℝ)) * (1 + 1/s))
    (D := K / s * N * exp (-2 * (N:ℝ))) hs J Q (budget_joint hu hs hD c) ?_ htime)
    (add_le_add le_rfl (cost hs ht hB N))
  intro θ hθ
  have hp := hs.trans_le hθ.1
  obtain ⟨_,_,_,_,G,H,_,hb⟩ := hu.profile (2*s) (by positivity)
  have hf := hb θ hp hθ.2
  have hd := log_diff hu hp
  have hdata := of_flux hd hf
  have hi := hdata.test_int hs hL (majorant_bound (N := N) hL) (majorant_integrable hL)
  have hj := (hgen hn hs ht hd hf (majorant_bound hL) (majorant_integrable hL)).1
  refine ⟨hD.continuous_expectation (by positivity) hi,?_⟩
  intro t ht'
  refine ⟨_,hD.hasDerivAt_test (hdata.test_smooth hs) hi hj ht'.1,?_⟩
  have he := (hgen hn hs ht hd hf (hD.bound t ht'.1.le) (hD.integrable t ht'.1.le)).2
  unfold Q
  linarith only [he]

end FengWangKac.ShortMiddle
