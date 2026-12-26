import FengWangKac.ShortHeatEndpoint
import FengWangKac.ShortLogSegments
import FengWangKac.ShortTailBranch

/-!
# Summing the two heat endpoint comparisons

The same heat estimate holds for every one-particle marginal after
division by the reference prefactor. Summing contributes a factor
of the particle count, and restoring the prefactor gives exponential
decay in that count.
-/

noncomputable section
open MeasureTheory Real

namespace FengWangKac.ShortLog

open ShortHeat

variable {N : ℕ} {L α A : ℝ}

theorem marginal_ends (hL : 0 < L) (hα : 0 < α) (hA : 0 < A) :
    ∃ B > (0:ℝ), ∀ {a : InitialBounds}, a.L₀ = L → ∀ u, LocalLandauInputs a u →
      ∀ s, 0 < s → 3*s ≤ 1/(64*π*L) → ∀ {N : ℕ} (g : Fin N → Velocity → ℝ),
      (∀ i, Admissible α (g i)) →
      (exp (-2*(N:ℝ))*A) * (∑ i, ∫ v, logDensity (u 0) v * g i v) ≤
        (exp (-2*(N:ℝ))*A) * (∑ i, pairing (u s) (g i) s) + B*N*exp (-2*(N:ℝ)) ∧
      (exp (-2*(N:ℝ))*A) * (∑ i, pairing (u (2*s)) (g i) s) ≤
        (exp (-2*(N:ℝ))*A) * (∑ i, ∫ v, logDensity (u (3*s)) v * g i v) + B*N*exp (-2*(N:ℝ)) := by
  obtain ⟨K,hK,hc⟩ := end_costs hL hα
  refine ⟨A*K,by positivity,?_⟩
  intro a he u h s hs ht n g hg
  have hb (i : Fin n) := hc he u h (g i) (hg i) s hs ht _ _ (pairing_initial h hα (hg i))
    (pairing_backward h hα (hg i) (show 0 < 3*s by positivity))
  have hsum {p q : Fin n → ℝ} (hp : ∀ i, p i ≤ q i + K) :
      exp (-2*(n:ℝ))*A * (∑ i, p i) ≤
      exp (-2*(n:ℝ))*A * (∑ i, q i) + A*K*n*exp (-2*(n:ℝ)) := by
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => hp i)) (by positivity : 0 ≤ exp (-2*(n:ℝ))*A)).trans_eq ?_
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  exact ⟨hsum (fun i => (hb i).1),hsum (fun i => (hb i).2)⟩

theorem branch_data {a : InitialBounds} {u : ℝ → Velocity → ℝ}
    (he : a.L₀ = L) (h : LocalLandauInputs a u) (hn : 0 < N)
    {F : ℝ → Configuration N → ℝ} (hF : IsWeakKacSolution F) (hi : F 0 = tensorDensity (u 0))
    (t : ℝ) (ht : 0 ≤ t) :
    ShortTail.Dominated L (ShortTail.branch L (F t)) ∧
    Integrable (ShortTail.branch L (F t)) ∧
    0 < ∫ V, ShortTail.branch L (F t) V := by
  subst L
  have hp : 0 < ∫ V, ShortTail.branch a.L₀ (F t) V :=
    (ShortTail.branch_mass hF hn h.initial hi t ht).symm ▸ ShortTail.discarded_pos hn h.initial
  exact ⟨ShortTail.dominated hF hn h.initial (Filter.EventuallyEq.of_eq hi) t ht,
    Integrable.of_integral_ne_zero hp.ne',hp⟩

end FengWangKac.ShortLog
