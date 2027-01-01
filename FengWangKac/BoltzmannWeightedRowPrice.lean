import FengWangKac.BoltzmannWeightedRowTurns

/-! # A local mixed estimate for the angular rows -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology InnerProductSpace ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
open Fisher Fisher.Temporal JointEntropyPair Sharp Sums Appendix LongTime
open Appendix.ClassicalUpgrade

variable {c C a A L B K M R U T t s d δ ε τ γ l D ν₀ κ η ρ θ Λ H I : ℝ}
variable {f g h ψ ϕ : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n m r k j : ℕ} {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {W : Rate} {α q x y z F G r₀ : ℝ}
variable {X : Spin} {P : Spin × Velocity → ℝ} {p : Pair} {e : Event}
variable {Z Φ : ℝ → ℝ}
variable {J : ℝ} {W' : Rate} {E : Event → ℝ}

namespace WeightedRow
open Fisher.LocalCap
variable {ι : ℝ}

open PolynomialLimit WeightedEndpoint

theorem range (hA : 0 < A) (hν : ν₀ ∈ Ioo (0:ℝ) 1) (hu : 2*A < (2-ν₀)*(1-ν₀)) :
    ∃ κ ∈ Ioo (0:ℝ) (1-ν₀), A ≤ κ ∧ κ ≤ 2*A ∧ ν₀ < splitExponent A κ := by
  have hd : 0 < 2-ν₀ := by linarith [hν.2]
  have h₁ : 2*A/(2-ν₀) < 1-ν₀ := (div_lt_iff₀ hd).mpr (hu.trans_eq (mul_comm _ _))
  have h₂ : 2*A/(2-ν₀) < 2*A :=
    (div_lt_iff₀ hd).mpr (by nlinarith [mul_pos hA (sub_pos.mpr hν.2)])
  obtain ⟨κ,hk,he⟩ := exists_between (lt_min h₁ h₂)
  have ha : A ≤ κ := le_trans ((le_div_iff₀ hd).mpr
    (by nlinarith [mul_pos hA hν.1])) hk.le
  have hp := hA.trans_le ha
  refine ⟨κ,⟨hp,lt_of_lt_of_le he (min_le_left _ _)⟩,ha,he.le.trans (min_le_right _ _),?_⟩
  have hh : 2*A/κ < 2-ν₀ := (div_lt_iff₀ hp).mpr (by linarith [(div_lt_iff₀ hd).mp hk])
  unfold splitExponent
  linarith only [hh]

theorem estimate (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hν : ν₀ < 1) (T : ℝ)
    (hA : A = -γ-2-ν₀) (hκ : 0 < κ) (he : A ≤ κ) (hu : κ ≤ 2*A)
    (hv : ν₀ < splitExponent A κ) :
    ∃ N ≥ (0:ℝ), ∀ t ∈ Ioc 0 T, limitCost 21 S φ t ≠ ⊤ →
      ∀ L > (0:ℝ), PotentialBound (-2-ν₀-κ) (u t) (WeightedEndpoint.major 0 S φ t * L^κ) →
        Turns b γ (u t) (N * (WeightedEndpoint.major 0 S φ t * L^A)) := by
  obtain ⟨R,hR,hr⟩ := WeightedEndpoint.scheme 0 S hb hν T
  let M := max 1 R
  have hM := zero_lt_one.trans_le (le_max_left (1:ℝ) R)
  refine ⟨turnPrice b A κ M,turnPrice_nn hb.folded _ _ hM.le,?_⟩
  intro t ht hc L hL hp
  have hm := major_pos 0 S φ t
  have h₀ : turnPrice b A κ M * (WeightedEndpoint.major 0 S φ t * L^A) =
      turnPrice b A κ (M * WeightedEndpoint.major 0 S φ t) * L^A := by
    unfold turnPrice splitPrice
    ring
  rw [h₀]
  apply potential_turns hl ht.1.le hν.le hb hA hκ he hu hv hL
  · intro w
    refine (cost_frequently 21 S ht.1 hc).mono fun n hn => ?_
    apply ((hr (φ n) t (Ioc_subset_Icc_self ht) w).1).trans
    refine (mul_le_mul_of_nonneg_left ?_ hR.le).trans (mul_le_mul_of_nonneg_right
      (show R ≤ M from le_max_right _ _) hm.le)
    unfold WeightedEndpoint.major
    change 1 + PolynomialLimit.dissipation 21 S (φ n) t ≤ 2 + (limitCost 21 S φ t).toReal
    linarith only [hn]
  intro w
  exact (hp w).trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left hm.le (le_max_left _ _)) (Real.rpow_nonneg hL.le _))

end WeightedRow
end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
