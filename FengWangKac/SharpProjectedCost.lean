import FengWangKac.SharpSelectedPairing
import FengWangKac.SharpSelectedDual
import FengWangKac.SharpCrowdedEntropy

/-!
# The pointwise estimate on good configurations

Both the retained and discarded terms pay epsilon times the collision
form. The remaining costs are the two conditional squares and the
energy of the crowded labels. No velocity cutoff enters their coefficients.
-/

noncomputable section
open MeasureTheory Finset Real
open scoped InnerProductSpace

namespace FengWangKac.Sharp

variable {N : ℕ} {L K G H B R b r c ε : ℝ} {f : Velocity → ℝ} {V : Configuration N}

def dualFactor (c ε : ℝ) := 1 / (4 * (ε / 7 * c ^ 3))

def crowdFactor (G H B K L c ε : ℝ) :=
  dualFactor c ε * rowCost B K L + tailPairConstant G H ε * K / 2

def fluxCost (G H B K L c ε b r : ℝ) (f : Velocity → ℝ) (R : ℝ) (V : Configuration N) :=
  dualFactor c ε * dualControl K L b r f R V +
    crowdFactor G H B K L c ε * crowdedEnergy L V

theorem projected_cost (hN : 0 < N) (he : V ∈ lowEnergy K N)
    (h : FluxBounds f G H) (hF : RadialBound f G H R B) (hB : 0 < B)
    (hm : ∀ v, ‖smallMeanFlux f R v‖ ≤ B) (hK : 0 < K) (hL : 0 < L)
    (hb : 0 < b) (hr : 0 < r) (hc : 0 < c) (hε : 0 < ε)
    (hw : c ≤ (∑ i, particleWeights V i) / N)
    (hk : c ≤ covarianceKappa (particleWeights V) (centered (particleWeights V) V))
    (p : Configuration N) :
    -(∑ i, ⟪p i,projectedTest V (smallFluxTest f R V) i⟫_ℝ) ≤
      2*ε * collisionForm V p + fluxCost G H B K L c ε b r f R V := by
  rw [selected_pairing V p f R L hN]
  have hq := projected_pairing V p (selectedTest L f R V) hN hc hε hw hk
  have hu := selected_dual hN he h hF hB hm hK hL hb hr
  refine (add_le_add (hq.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hu (by positivity)))) (removed_cost h hε L R hN he p)).trans_eq ?_
  unfold fluxCost crowdFactor dualFactor
  ring

/-- A cost bounded by a multiple of the total entropy plus one. -/
structure EntropyCost (F P : Configuration N → ℝ) (U : Configuration N → ℝ) (C : ℝ) : Prop where
  integrable : Integrable (fun V => U V * F V)
  estimate : (∫ V, U V * F V) ≤ C * (N * normalizedEntropy F P + 1)

namespace EntropyCost

variable {F P U W : Configuration N → ℝ} {A Z : ℝ}

theorem add (hu : EntropyCost F P U A) (hw : EntropyCost F P W Z) :
    EntropyCost F P (fun V => U V + W V) (A + Z) := by
  constructor
  · simp only [add_mul]
    exact hu.integrable.add hw.integrable
  · simp only [add_mul]
    rw [integral_add hu.integrable hw.integrable]
    exact add_le_add hu.estimate hw.estimate

theorem scale (hu : EntropyCost F P U A) (hz : 0 ≤ Z) :
    EntropyCost F P (fun V => Z * U V) (Z * A) := by
  constructor
  · simp only [mul_assoc]
    exact hu.integrable.const_mul _
  · simp only [mul_assoc,integral_const_mul]
    exact mul_le_mul_of_nonneg_left hu.estimate hz

theorem of_bound (he : EntropyPair F P) (hi : Integrable (fun V => U V * F V))
    (hh : (∫ V, U V * F V) ≤ N * normalizedEntropy F P + A) :
    EntropyCost F P U (1 + |A|) := by
  refine ⟨hi,hh.trans ?_⟩
  linarith only [le_abs_self A,mul_nonneg (abs_nonneg A)
    (mul_nonneg (Nat.cast_nonneg N) he.entropy_nonneg)]

end EntropyCost

end FengWangKac.Sharp
