import FengWangKac.BoltzmannCoerciveSpeed

/-! # Uniform comparison of squared defects with the original production integrand -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace HardRelaxation
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x y z x' y' z' U B' N P Q Y₀ η δ₀ μ₀ ξ ρ θ₀ h₀ k₀ : ℝ}
variable {u₀ u₁ v₀ v₁ w₀ w₁ z₀ z₁ : ℝ} {e : Event} {h : Velocity → ℝ}
variable {zv : Velocity} {seq : ℕ → Velocity → ℝ}
open Metric
variable {U₀ : Orthogonal} {T₀ T₁ T₂ : Velocity → Velocity} {w' v' z'v : Velocity}
variable {κ : Velocity → ℝ} {φ : ℕ → ℕ} {μ' : Measure Pair}

variable {S T : Offset}

theorem positions_factor (h : Change (positions S T)) (hc : 0 < c) (hA : 0 < A)
    (_hR : 1 ≤ R) :
    ∃ B > (0:ℝ), ∀ p : Pair, ‖p‖ ≤ R →
      ‖p.2‖ ≤ B * (speed (positions S T p) * (c^2 * pairBell A (positions S T p))) := by
  obtain ⟨K,hK,hb⟩ := displacement h
  have hk : 0 < K := one_pos.trans_le hK
  let F := c^2 * exp (-A * (2 * (K*R)^2))
  have hf : 0 < F := mul_pos (pow_pos hc _) (exp_pos _)
  refine ⟨K/F,div_pos hk hf,?_⟩
  intro p hp
  obtain ⟨ha,hd⟩ := hb p
  have he : energy (positions S T p) ≤ 2*(K*R)^2 :=
    (energy_from_norm _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      (ha.trans (mul_le_mul_of_nonneg_left hp hk.le)) _) (by norm_num))
  have hl : F ≤ c^2 * pairBell A (positions S T p) := mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonpos_left he (neg_nonpos.mpr hA.le))) (sq_nonneg _)
  refine hd.trans ?_
  rw [← mul_assoc,div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ hf]
  exact mul_le_mul_of_nonneg_left hl (mul_nonneg hk.le (speed_nonneg _))

theorem positions_control (h : Change (positions S T)) (hc : 0 < c) (hA : 0 < A)
    (hR : 1 ≤ R) :
    ∃ B > (0:ℝ), ∀ {C a r : ℝ} {f g : Velocity → ℝ}, Trial c C a A g f r →
      ∀ p : Pair, ‖p‖ ≤ R → ∀ σ, ‖p.2‖ * violation (signal r f g) (positions S T p,σ) ^ 2 ≤
        B * (r^2 * cost f (positions S T p,σ)) := by
  obtain ⟨B,hB,hb⟩ := positions_factor h hc hA hR
  refine ⟨B,hB,?_⟩
  intro C a r f g d p hp σ
  refine (mul_le_mul_of_nonneg_right (hb p hp) (sq_nonneg _)).trans ?_
  rw [mul_assoc B,mul_assoc (speed _)]
  exact mul_le_mul_of_nonneg_left (d.violation_cost (positions S T p,σ)) hB.le

end HardRelaxation

end FengWangKac.Boltzmann
