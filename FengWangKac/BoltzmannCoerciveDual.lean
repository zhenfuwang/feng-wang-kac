import FengWangKac.BoltzmannCoerciveOrthogonality

/-! # Dual control of normalized density differences by the symmetric entropy -/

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
variable {scale : ℕ → ℝ} {seq' : ℕ → Velocity → ℝ}

theorem linear_estimate (hB : 0 < B) (hx : x^2 ≤ B*U) (y : ℝ) :
    x*y ≤ (1/8)*U + 2*(B*y^2) := by
  apply le_of_mul_le_mul_left _ hB
  linarith only [hx,sq_nonneg (x - 4*B*y)]

theorem Trial.linear (d : Trial c C a A g f r) (v : Velocity) (y : ℝ) :
    current r f g v * y ≤ (1/8)*(r^2 * density f g v) + 2*(bell C a v * y^2) :=
  linear_estimate (mul_pos d.base.upper_pos (exp_pos _)) (d.current_sq v) y

def outer (C a R : ℝ) (h : Velocity → ℝ) :=
  (ball (0:Velocity) R)ᶜ.indicator (fun v => bell C a v * h v^2)

theorem Trial.truncated (d : Trial c C a A g f r) (h : Velocity → ℝ) (R : ℝ) (v : Velocity) :
    r^2 * (ball (0:Velocity) R).indicator (density f g) v ≤
      current r f g v * h v + (1/8)*(r^2 * density f g v) +
        2*C * localError R (signal r f g) h v + 2 * outer C a R h v := by
  unfold localError squareOn outer
  by_cases hv : v ∈ ball (0:Velocity) R
  · rw [indicator_of_mem hv,indicator_of_mem hv,Pi.sub_apply,
      indicator_of_notMem (notMem_compl_iff.mpr hv)]
    have hl := d.linear v (signal r f g v - h v)
    have hb : bell C a v ≤ C := mul_le_of_le_one_right d.base.upper_pos.le
      (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr d.base.decay.le)
        (sq_nonneg _)))
    have he : current r f g v * signal r f g v = r^2 * density f g v := Trial.dual _
    linarith only [hl,he,mul_le_mul_of_nonneg_right hb (sq_nonneg (signal r f g v - h v))]
  rw [indicator_of_notMem hv,indicator_of_notMem hv,indicator_of_mem (mem_compl hv)]
  linarith only [d.linear v (-h v)]

end HardRelaxation

end FengWangKac.Boltzmann
