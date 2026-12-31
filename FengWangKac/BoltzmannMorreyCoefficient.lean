import FengWangKac.BoltzmannMorreyLoss
import FengWangKac.BoltzmannMorreyCollision

/-! # Choosing the small local mass parameter independently of the stopping time -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w z : Velocity}
variable {P : Velocity →L[ℝ] Velocity →L[ℝ] ℝ}
variable {ι : Type*} {b : Angular} {β : ℝ → ℝ}
variable {u q : ℝ → Velocity → ℝ} {h : Velocity → ℝ}
variable {x y p : Velocity} {L' C' A' a' c' K' α θ Λ U : ℝ}
variable {seq seq' : ℕ → Velocity → ℝ} {H : ℝ → ℝ} {times : ℕ → ℝ}
variable {n k j : ℕ} {p₀ p₁ p₂ : Pair} {σ : Direction} {W : Rate} {e : Direction}
variable {X Y x₀ x₁ x₂ y₀ y₁ y₂ z₀ z₁ s₀ s₁ m q₀ a₀ b₀ d₀ : ℝ} {x₃ : Spin}
variable {F G : Pair → ℝ} {H₀ : Event → ℝ} {S : Set Velocity} {μ : Measure Velocity}
variable {t ρ η κ μ₀ χ ζ τ₀ θ₀ θ₁ a₁ δ₀ δ₁ e₀ e₁ : ℝ}
namespace Morrey

theorem parameters (hν : 0 < ν₀) (hl : 0 < l) (hR : 0 < R) (b : Angular) (γ κ : ℝ) :
    ∃ d ε, 0 < d ∧ 0 < ε ∧ 64*R*span R^3*ε ≤ d ∧
    4*b.betaTwo*(d*price γ + shells κ ν₀*ε) ≤ bandCost l 1 ν₀*damping R := by
  have ha := mul_pos (bandCost_pos hl zero_lt_one ν₀) (damping_pos hR)
  have hb := b.second_pos
  have hc := price_nonneg γ
  have hs := shells_pos κ hν
  have hp := lt_of_lt_of_le zero_lt_one (span_one hR)
  let d := (bandCost l 1 ν₀*damping R)/(4*b.betaTwo*(price γ + shells κ ν₀))
  have hd : 0 < d := by unfold d; positivity
  let ε := min d (d/(64*R*span R^3))
  have hε : 0 < ε := by unfold ε; positivity
  refine ⟨d,ε,hd,hε,?_,?_⟩
  · rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  · apply (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (show ε ≤ d from min_le_left _ _) hs.le))
      (by positivity : 0 ≤ 4*b.betaTwo)).trans_eq
    have hi : d*(4*b.betaTwo*(price γ+shells κ ν₀)) = bandCost l 1 ν₀*damping R :=
      div_mul_cancel₀ _ (by positivity)
    linarith only [hi]

theorem small (hk : κ ≤ 3) (hR : 0 < R) (hX : 1 ≤ X)
    (hε : 0 < ε) (hp : 64*R*span R^3*ε ≤ d)
    (hr : 0 < r) (he : M*r^3 = d/X^3*r^κ)
    (hm : m ≤ ε/X^6*(span R*X*r)^κ) :
    64*R*m ≤ M*r^3 := by
  have hx : 0 < X := zero_lt_one.trans_le hX
  have hs := lt_of_lt_of_le zero_lt_one (span_one hR)
  have hi : (span R * X)^κ ≤ (span R * X)^3 := by
    rw [← Real.rpow_ofNat (span R * X) 3]
    exact Real.rpow_le_rpow_of_exponent_le (one_le_mul_of_one_le_of_one_le (span_one hR) hX) hk
  rw [Real.mul_rpow (by positivity) hr.le] at hm
  have hh := hm.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hi (by positivity : 0 ≤ r^κ)) (by positivity))
  refine (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 64*R)).trans ?_
  rw [he,show 64*R*(ε/X^6*((span R*X)^3*r^κ)) = (64*R*span R^3*ε)/X^3*r^κ by field_simp]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hp (by positivity)) (by positivity)

end Morrey
end Continuation
end FengWangKac.Boltzmann
