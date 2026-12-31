import FengWangKac.BoltzmannHSLmAdd

/-! # Small angular perturbations preserve any strict sphere constant -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ} {e e' : Direction} {b₁ b₂ b' : Angular}
variable {ν₁ ν₂ D₁ D₂ l₁ l₂ : ℝ} {β₁ β₂ : ℝ → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ}
variable {φ : ℕ → ℕ} {ψ : Velocity → ℝ}



def tolerance (b b₁ : Angular) (Λ α : ℝ) :=
  (1 - α / Λ) / (α * (b₁.betaTwo / b.betaTwo))

theorem tolerance_pos (b b₁ : Angular) (hα : 0 < α) (h : α < Λ) :
    0 < tolerance b b₁ Λ α :=
  div_pos (sub_pos.mpr ((div_lt_one (hα.trans h)).mpr h))
    (mul_pos hα (div_pos b₁.second_pos b.second_pos))

theorem Adds.gap (h : Adds b b₁ b' ε) (hg : Fisher.SphereGap b Λ)
    (hα : 0 < α) (ha : α < Λ) (hε : 0 ≤ ε) (he : ε ≤ tolerance b b₁ Λ α) :
    Fisher.SphereGap b' α := by
  have hΛ := hα.trans ha
  have hu := (le_div_iff₀ (mul_pos hα (div_pos b₁.second_pos b.second_pos))).mp he
  have hc : α / Λ + α * ε * (b₁.betaTwo / b.betaTwo) ≤ 1 := by linarith only [hu]
  have h₁ := (div_pos hα hΛ).le
  have h₂ := mul_nonneg (mul_nonneg hα.le hε) (div_pos b₁.second_pos b.second_pos).le
  have hh : ENNReal.ofReal (α / Λ) +
      ENNReal.ofReal α * ENNReal.ofReal ε * ENNReal.ofReal (b₁.betaTwo / b.betaTwo) ≤ 1 := by
    rw [← ENNReal.ofReal_mul hα.le,← ENNReal.ofReal_mul (mul_nonneg hα.le hε),
      ← ENNReal.ofReal_add h₁ h₂]
    exact (ENNReal.ofReal_le_ofReal hc).trans_eq ENNReal.ofReal_one
  intro g hs hev
  rw [h.integral hε (Curvature.contrast_cont hs).measurable,
    h.integral hε (Curvature.iterated_cont hs).measurable,mul_add]
  have hx : ENNReal.ofReal (α / Λ) * ENNReal.ofReal Λ = ENNReal.ofReal α := by
    rw [← ENNReal.ofReal_mul h₁,div_mul_cancel₀ _ hΛ.ne']
  have hi := mul_le_mul_of_nonneg_left (hg g hs hev) (a := ENNReal.ofReal (α / Λ)) bot_le
  rw [← mul_assoc,hx] at hi
  have hj := mul_le_mul_of_nonneg_left (transfer b b₁ hs hev)
    (a := ENNReal.ofReal α * ENNReal.ofReal ε) bot_le
  rw [← mul_assoc] at hj
  rw [← mul_assoc (ENNReal.ofReal α) (ENNReal.ofReal ε)]
  refine (add_le_add hi hj).trans ?_
  rw [← add_mul]
  exact (mul_le_of_le_one_left bot_le hh).trans (le_add_right le_rfl)

theorem Adds.unfolded_gap (h : Adds b b₁ b' ε) (hg : Fisher.SphereGap (unfolded b) Λ)
    (hα : 0 < α) (ha : α < Λ) (hε : 0 ≤ ε) (he : ε ≤ tolerance b b₁ Λ α) :
    Fisher.SphereGap (unfolded b') α := by
  apply h.unfold.gap hg hα ha hε
  have hh (b : Angular) : (unfolded b).betaTwo = b.betaTwo := symmetric_second b pole
  rwa [tolerance,hh,hh]

end Continuation.Viscosity
end FengWangKac.Boltzmann
