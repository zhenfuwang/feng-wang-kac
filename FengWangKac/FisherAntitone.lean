import FengWangKac.FisherPair

/-!
# Monotonicity from the symmetric Fisher variation

The sign of the pair integral is only needed at positive times.
Continuity at the initial time extends the monotonicity to the closed
half-line and identifies the upper bound with the initial information.
-/

noncomputable section
open MeasureTheory Set

namespace FengWangKac.LocalLandauInputs

variable {a : InitialBounds} {u : ℝ → Velocity → ℝ}

theorem fisher_antitone_of_pair (h : LocalLandauInputs a u)
    (hpair : ∀ t, 0 < t → (∫ p, fisherPair (u t) p) ≤ 0) :
    AntitoneOn (fun t => ∫ v, ‖logGradient (u t) v‖ ^ 2 * u t v) (Ici 0) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _) h.fisher_continuous
    (f' := fun t => (∫ p, fisherPair (u t) p) / 2) ?_ ?_
  · intro t ht
    rw [interior_Ici] at ht
    exact (h.fisher_pair_derivative t ht).2.hasDerivWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    exact div_nonpos_of_nonpos_of_nonneg (hpair t ht) (by norm_num)

theorem fisher_le_of_pair (h : LocalLandauInputs a u)
    (hpair : ∀ t, 0 < t → (∫ p, fisherPair (u t) p) ≤ 0)
    (t : ℝ) (ht : 0 ≤ t) :
    (∫ v, ‖logGradient (u t) v‖ ^ 2 * u t v) ≤ a.I₀ :=
  (h.fisher_antitone_of_pair hpair (left_mem_Ici) ht ht).trans_eq h.initial.fisher

end FengWangKac.LocalLandauInputs
