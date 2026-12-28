import FengWangKac.BoltzmannAppendixJetSum

/-! # One polynomial weight suffices in a collision product -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
namespace Regularized
open Higher HigherBernstein Bernstein Decay
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x₀ y₀ z ξ η : Velocity} {h h₀ g₀ f₀ : Velocity → ℝ}
variable {D' U U' V₀ B' σ₀ σ₁ α₀ L₀ L₁ L₂ R₀ t₀ T₀ : ℝ}
variable {k₀ m₀ j₀ : ℕ} {u₀ : ℝ → Velocity → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ} {rates : ℕ → Rate}
variable {stops : ℕ → ℝ} {φ : ℕ → ℕ}
variable {ρ : Measure ℝ} {Λ Λ₀ P₀ : ℝ} {P : Velocity → ℝ} {I : Word} {j₁ j₂ : Fin 3}

theorem kick_energy (v : Velocity) (s : ℝ) (x : Spin) :
    energy (v + kick s x,partner v x - kick s x) = energy (v,partner v x) := by
  have hp : v + kick s x + (partner v x - kick s x) = v + partner v x := by abel
  have hm : v + kick s x - (partner v x - kick s x) = spoke x s := by
    unfold kick partner
    module
  have hp' := congrArg (fun z : Velocity => ‖z‖ ^ 2) hp
  have hm' : ‖v + kick s x - (partner v x - kick s x)‖^2 = ‖v-partner v x‖^2 := by
    rw [hm,partner,sub_sub_cancel,spoke_norm,spoke_norm]
  dsimp only at hp'
  rw [norm_add_sq_real,norm_add_sq_real v (partner v x)] at hp'
  rw [norm_sub_sq_real,norm_sub_sq_real v (partner v x)] at hm'
  unfold energy
  dsimp only
  linarith only [hp',hm']

theorem shield_compare (hR : 0 ≤ R) (he : bracket v ^ 2 ≤ 2 * bracket w ^ 2) :
    shield R w ≤ 16 * shield R v := by
  have ht : tail 8 w ≤ 16 * tail 8 v := by
    rw [tail,tail,← div_eq_mul_inv,le_div_iff₀ (pow_pos (bracket_pos v) _),
      inv_mul_le_iff₀ (pow_pos (bracket_pos w) _)]
    have hh := pow_le_pow_left₀ (sq_nonneg _) he 4
    rw [mul_pow,← pow_mul,← pow_mul] at hh
    norm_num at hh
    linarith only [hh]
  unfold shield
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 16)]
  exact le_min ((min_le_left _ _).trans (by norm_num))
    ((min_le_right _ _).trans ((mul_le_mul_of_nonneg_left ht hR).trans_eq (mul_left_comm _ _ _)))

theorem shield_product {y z : Velocity} (hR : 0 ≤ R) (he : energy (y,z) = energy (v,w)) :
    shield R y * shield R z ≤ 16 * shield R v := by
  simp only [energy] at he
  rcases le_total ‖y‖ ‖z‖ with h|h
  · refine (mul_le_of_le_one_left (shield_nonneg hR z) (shield_one R y)).trans
      (shield_compare hR ?_)
    rw [bracket_sq,bracket_sq]
    linarith only [he,pow_le_pow_left₀ (norm_nonneg y) h 2,sq_nonneg ‖w‖]
  refine (mul_le_of_le_one_right (shield_nonneg hR y) (shield_one R z)).trans
    (shield_compare hR ?_)
  rw [bracket_sq,bracket_sq]
  linarith only [he,pow_le_pow_left₀ (norm_nonneg z) h 2,sq_nonneg ‖w‖]

theorem cap_product {y z : Velocity} (hf : Cap f K R) (hg : Cap g M R)
    (he : energy (y,z) = energy (v,w)) :
    |f y * g z| ≤ 16 * K * M * shield R v := by
  rw [abs_mul]
  refine (mul_le_mul (hf.le y) (hg.le z) (abs_nonneg _)
    (mul_nonneg hf.nonneg (shield_nonneg hf.radius _))).trans ?_
  rw [mul_mul_mul_comm]
  exact (mul_le_mul_of_nonneg_left (shield_product hf.radius he)
    (mul_nonneg hf.nonneg hg.nonneg)).trans_eq (by ring)

end Regularized
end Appendix

end FengWangKac.Boltzmann
