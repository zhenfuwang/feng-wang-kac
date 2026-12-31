import FengWangKac.BoltzmannMorreyClip

/-! # The length scale for peak absorption in the critical Morrey class -/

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

theorem radius (hk : 0 < κ) (hk' : κ < 3) (hd : 0 < d) (ht : 0 < t)
    (hX : 1 ≤ X) (hM : 0 < M) (hm : d/t^(3-κ) ≤ M) :
    ∃ r, 0 < r ∧ X*r ≤ t ∧ M*r^3 = d/X^3*r^κ := by
  have hα : 0 < 3-κ := sub_pos.mpr hk'
  have hx : 0 < X := by linarith
  let r := (d/(X^3*M))^(3-κ)⁻¹
  have hr : 0 < r := by unfold r; positivity
  have he : r^(3-κ) = d/(X^3*M) := by
    rw [show r = _ from rfl,← Real.rpow_mul (by positivity : 0 ≤ d/(X^3*M)),
      inv_mul_cancel₀ hα.ne',Real.rpow_one]
  refine ⟨r,hr,?_,?_⟩
  · apply (Real.rpow_le_rpow_iff (by positivity) ht.le hα).mp
    rw [Real.mul_rpow hx.le hr.le,he]
    have hp : X^(3-κ) ≤ X^3 := by
      rw [← Real.rpow_ofNat X 3]
      exact Real.rpow_le_rpow_of_exponent_le hX (by linarith)
    apply (mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ d/(X^3*M))).trans
    rw [show X^3 * (d/(X^3*M)) = d/M by field_simp,div_le_iff₀ hM,mul_comm]
    exact (div_le_iff₀ (by positivity)).mp hm
  · rw [Real.rpow_sub hr,Real.rpow_ofNat] at he
    have h := (div_eq_div_iff (by positivity) (by positivity)).mp he
    field_simp
    linarith only [h]

theorem scale (hk : 0 < κ) (hk' : κ < 3) (hd : 0 < d) (hs : 0 < s₀) (hR : 0 < R) :
    ∃ m, ∀ M X : ℝ, 1 ≤ X → 0 < M → m ≤ M →
      ∃ r, 0 < r ∧ span R * X * r ≤ s₀ ∧ 2*r ≤ π/2 ∧ M*r^3 = d/X^3*r^κ := by
  have hp := lt_of_lt_of_le zero_lt_one (span_one hR)
  let t := min (s₀/span R) (π/4)
  have ht : 0 < t := by unfold t; positivity
  refine ⟨d/t^(3-κ),fun M X hx hM hm => ?_⟩
  obtain ⟨r,hr,he,h⟩ := radius hk hk' hd ht hx hM hm
  refine ⟨r,hr,?_,?_,h⟩
  · rw [mul_assoc,mul_comm]
    exact (le_div_iff₀ hp).mp (he.trans (min_le_left _ _))
  · linarith only [he.trans (min_le_right _ _),le_mul_of_one_le_left hr.le hx]

end Morrey
end Continuation
end FengWangKac.Boltzmann
