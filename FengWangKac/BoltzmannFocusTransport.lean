import FengWangKac.BoltzmannFocusDerivative

/-! # Recovering observations near the fixed center from a larger terminal cap -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace LocalMass.Kato.InteriorTrace
open Frozen Fisher.LocalCap

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {Q N₀ R₀' H₀ θ₀' ξ₀ V E E₀ F₁ G₀ U₀ : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {L₀ A₁ J₀ P₁ Y₀ b₁ u₀ H₁ H₂ H₃ δ₁ : ℝ}
variable {d₂ d₃ j₁ k₁ μ₁ μ₂ e₁ e₂ e₃ p₁ p₂ p₃ z₁ z₂ r₁ : ℝ}

theorem compare_shade (ha : 0 < a) (hq : 1 ≤ Q) (hz : ‖z-y‖ ≤ 5*(Q*a))
    (n : ℕ) (v : Velocity) : shade n a z v ≤ 52^n*shade n (Q*a) y v := by
  have hq' := zero_lt_one.trans_le hq
  rw [shade,shade,← mul_pow]
  refine pow_le_pow_left₀ (div_nonneg (sq_nonneg _) (square_pos ha _).le) ?_ n
  have hh : square (Q*a) (v-y) ≤ 52*Q^2*square a (v-z) := by
    have hv : ‖v-y‖ ≤ ‖v-z‖ + 5*(Q*a) :=
      (norm_sub_le_norm_sub_add_norm_sub v z y).trans (add_le_add le_rfl hz)
    unfold square
    have hm := mul_le_mul_of_nonneg_right (one_le_pow₀ hq (n := 2)) (sq_nonneg ‖v-z‖)
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hv 2,
      sq_nonneg (‖v-z‖-5*(Q*a)),hm,sq_nonneg ‖v-z‖,sq_nonneg (Q*a)]
  rw [← mul_div_assoc,div_le_div_iff₀ (square_pos ha _) (square_pos (mul_pos hq' ha) _)]
  exact (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans_eq (by ring)

theorem compare_shadow (hf : Density f) (ha : 0 < a) (hq : 1 ≤ Q) (hn : 1 ≤ n)
    (hz : ‖z-y‖ ≤ 5*(Q*a)) :
    shadow n a z f ≤ 52^n*maximum n (Q*a) a y f := by
  obtain ⟨v,hv⟩ := attained hf ha hn z
  have h := below hf (mul_pos (zero_lt_one.trans_le hq) ha) ha hn v y
  rw [hv.eq,focus]
  refine (mul_le_mul_of_nonneg_right (compare_shade ha hq hz n v)
    (CapMass.cap_nonneg hf _ _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem observations (hf : Density f) (hg : Density g) (hr : 0 < r) (hR : 1 ≤ R)
    (hQ : 1 ≤ Q) (hn : 1 ≤ n) (hk : 0 < κ)
    (hB : Budget f (R*r) κ P)
    (h : ∀ z, shadow n (R*r) z f ≤ 2*shadow n (R*r) z g)
    (hh : maximum n (Q*(R*r)) (R*r) y g ≤ ε*(R*r)^κ) (hx : ‖x-y‖ ≤ Q*(R*r)) :
    Watch f x r R Q (localSize n ε R κ*r^κ) (remoteSize P R κ*r^κ) := by
  have hR' := zero_lt_one.trans_le hR
  have hq := zero_lt_one.trans_le hQ
  have ha := mul_pos hR' hr
  constructor
  · intro z hz
    have h₁ : ‖z-y‖ ≤ 5*(Q*(R*r)) := by
      linarith [norm_sub_le_norm_sub_add_norm_sub z x y,
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hr.le hR) hq.le]
    refine (cap_bound hf ha hn z).trans ((h z).trans ?_)
    refine (mul_le_mul_of_nonneg_left ((compare_shadow hg ha hQ hn h₁).trans
      (mul_le_mul_of_nonneg_left hh (by positivity))) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
    rw [localSize,Real.mul_rpow hR'.le hr.le]
    ring
  intro z
  rw [remoteSize,mul_assoc,← Real.mul_rpow hR'.le hr.le]
  exact hB.cap hf hk ha le_rfl z

end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
