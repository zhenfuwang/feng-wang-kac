import FengWangKac.BoltzmannPowerWeightEnergy

/-! # Uniform polynomial differences on a collision shell -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Fisher
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {ξ η z y p₁ p₂ q₁ q₂ : Velocity} {e d₀ e' : Direction} {r' Λ U J₀ B₀ K₀ D₀ : ℝ}
variable {x₀ x₁ x₂ : Event} {m₀ : ℕ} {h : Velocity → ℝ}
variable {P P' : Event → ℝ} {q₀ : Pair} {S₀ : Shell} {F₀ : Frame} {x₃ : Spin}
variable {G₀ G₁ G₂ : Velocity →L[ℝ] ℝ} {ι : Type*} [MeasurableSpace ι] {π₀ : Measure ι}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {φ φ₀ : Velocity → Velocity} {s₀ d₁ d₂ : ℝ} {i₀ : Fin 3}
variable {rates : ℕ → Rate} {χ : Direction → ℝ} {P₀ : Pair → ℝ}
namespace PowerWeight
open Approximation
variable {seq seq' : ℕ → Velocity → ℝ}
variable {m : ℕ}
variable (j₀ : ℕ)
open Weighted
variable {X₀ Y₀ : ℝ}

def allowance (p : Pair) := degree j₀ * pairSize p^(j₀+1)
def margin (p : Pair) := allowance j₀ p * speed p

theorem allowance_pos (p : Pair) : 0 < allowance j₀ p :=
  mul_pos (degree_pos j₀) (pow_pos (pairSize_pos p) _)

theorem margin_nonneg (p : Pair) : 0 ≤ margin j₀ p :=
  mul_nonneg (allowance_pos j₀ _).le (speed_nonneg _)

theorem change (hx : 0 ≤ X₀) (hy : 0 ≤ Y₀) (h₁ : X₀ ≤ M) (h₂ : Y₀ ≤ M) :
    |X₀^(j₀+1) - Y₀^(j₀+1)| ≤ degree j₀ * M^j₀ * |X₀-Y₀| := by
  have hm := hx.trans h₁
  induction j₀ with
  | zero => simp [degree]
  | succ n ih =>
    have he : X₀^(n+1+1) - Y₀^(n+1+1) =
        (X₀^(n+1)-Y₀^(n+1))*X₀ + Y₀^(n+1)*(X₀-Y₀) := by ring
    rw [he]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg hx,abs_of_nonneg (pow_nonneg hy _)]
    refine (add_le_add (mul_le_mul ih h₁ hx (by have := degree_pos n; positivity))
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy h₂ _) (abs_nonneg _))).trans_eq ?_
    simp only [degree,Nat.cast_succ]
    ring

theorem shell_change (hx : 0 ≤ X₀) (hy : 0 ≤ Y₀) (h₁ : X₀ ≤ pairSize p)
    (h₂ : Y₀ ≤ pairSize p) (he : |X₀-Y₀| ≤ √(pairSize p) * speed p * d) (hd : 0 ≤ d) :
    |X₀^(j₀+1) - Y₀^(j₀+1)| ≤ margin j₀ p * d := by
  have hi : √(pairSize p) ≤ pairSize p :=
    (Real.sqrt_le_iff).mpr ⟨(pairSize_pos _).le,by nlinarith [pairSize_one p]⟩
  have hn := degree_pos j₀
  have hp := pairSize_pos p
  refine (change j₀ hx hy h₁ h₂).trans ((mul_le_mul_of_nonneg_left (he.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hi (speed_nonneg p)) hd))
      (by positivity)).trans_eq ?_)
  rw [margin,allowance,pow_succ]
  ring

def midpoint (p : Pair) := 1 + energy p/2

theorem midpoint_pos (p : Pair) : 0 < midpoint p := by
  have := energy_nonneg p
  unfold midpoint
  positivity

theorem midpoint_le (p : Pair) : midpoint p ≤ pairSize p := by
  unfold midpoint pairSize
  linarith only [energy_nonneg p]

theorem half_contrast (p : Pair) : |Weighted.contrast p| ≤ 2 * √(pairSize p) * speed p := by
  have hc := abs_real_inner_le_norm (center p) (incoming p:Velocity)
  rw [unit_norm,mul_one] at hc
  rw [Weighted.contrast_eq,abs_mul,abs_of_nonneg (mul_nonneg zero_le_two (speed_nonneg _))]
  exact (mul_le_mul_of_nonneg_left (hc.trans (center_le p))
    (mul_nonneg zero_le_two (speed_nonneg _))).trans_eq (by ring)

end PowerWeight
end Fisher
end FengWangKac.Boltzmann
