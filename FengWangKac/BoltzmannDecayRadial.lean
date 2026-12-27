import FengWangKac.BoltzmannDecayAngular

/-! # Relative-speed integration for polynomially decaying velocity profiles -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


namespace Decay
open Sums
open scoped ContDiff
variable {b : Angular} {β : ℝ → ℝ} {γ C D A B K L M R r t s a c T θ l ν : ℝ}
variable {i j k m n : ℕ} {f g h u₀ : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {v w x y z δ η ξ ζ : Velocity} {p q : Pair} {σ : Direction} {W : Rate}
variable {F G H : Pair → ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def radial (k : ℕ) (γ : ℝ) (v w : Velocity) :=
  tail k w + localPower γ (v-w)

def mass (k : ℕ) (γ : ℝ) := (∫ w, tail k w) + ∫ w, localPower γ w

theorem mass_nonneg (k : ℕ) (γ : ℝ) : 0 ≤ mass k γ :=
  add_nonneg (integral_nonneg (fun v => (tail_pos k v).le))
    (integral_nonneg (localPower_nonneg γ))

theorem radial_nonneg (k : ℕ) (γ : ℝ) (v w : Velocity) : 0 ≤ radial k γ v w :=
  add_nonneg (tail_pos k w).le (localPower_nonneg γ _)

theorem radial_int (hk : 4 ≤ k) (hγ : VerySoft γ) (v : Velocity) :
    Expected volume (radial k γ v) (mass k γ) := by
  have hi := (integrable_comp_sub_left _ v).mpr hγ.localPower_integrable
  refine ⟨(tail_int hk).add'' hi,?_⟩
  unfold radial mass
  rw [integral_add (tail_int hk) hi,integral_sub_left_eq_self]

theorem radial_first (hγ : VerySoft γ) (p : Pair) :
    speed p ^ γ * speed p ≤ 1 + localPower γ (relative p) := by
  have hp := speed_nonneg p
  by_cases he : speed p < 1
  · rw [localPower,Set.indicator_of_mem (show ‖relative p‖ ∈ Iio (1:ℝ) from he)]
    exact le_add_of_nonneg_of_le zero_le_one
      (mul_le_of_le_one_right (Real.rpow_nonneg hp _) he.le)
  have hs := le_of_not_gt he
  exact (mul_le_mul_of_nonneg_left (le_self_pow₀ hs (by decide : (2:ℕ) ≠ 0))
    (Real.rpow_nonneg hp γ)).trans (Packets.radial_majorant hγ p)

theorem cost_radial (hγ : VerySoft γ) (k : ℕ) (p : Pair) :
    tail k p.2 * cost p * speed p^γ ≤ 10 * radial k γ p.1 p.2 := by
  have he := Packets.radial_majorant hγ p
  rw [radialFactor] at he
  have hh : cost p * speed p^γ ≤ 10 * (1 + localPower γ (relative p)) := by
    unfold cost
    linarith only [he,radial_first hγ p]
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left hh (tail_pos k p.2).le).trans ?_
  change _ ≤ 10 * (tail k p.2 + localPower γ (relative p))
  linarith only [mul_le_of_le_one_left (localPower_nonneg γ (relative p)) (tail_one k p.2)]

def price (k : ℕ) (b : Angular) (γ : ℝ) := 10 * b.betaTwo * mass k γ

theorem price_nonneg (k : ℕ) (b : Angular) (γ : ℝ) : 0 ≤ price k b γ :=
  mul_nonneg (mul_nonneg (by norm_num) b.second_pos.le) (mass_nonneg _ _)

end Decay

end FengWangKac.Boltzmann
