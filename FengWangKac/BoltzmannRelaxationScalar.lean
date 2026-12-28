import FengWangKac.BoltzmannRelaxationSpeed

/-! # A weighted scalar inequality from logarithmic dissipation -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Relaxation
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {ξ η z y p₁ p₂ q₁ q₂ : Velocity} {e d₀ e' : Direction} {r' Λ U J₀ B₀ K₀ D₀ : ℝ}
variable {x₀ x₁ x₂ : Event} {m₀ : ℕ} {h : Velocity → ℝ}
variable {P P' : Event → ℝ} {q₀ : Pair} {S₀ : Shell} {F₀ : Frame} {x₃ : Spin}
variable {G₀ G₁ G₂ : Velocity →L[ℝ] ℝ} {ι : Type*} [MeasurableSpace ι] {π₀ : Measure ι}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {φ φ₀ : Velocity → Velocity} {s₀ d₁ d₂ : ℝ} {i₀ : Fin 3}
variable {rates : ℕ → Rate} {χ : Direction → ℝ} {P₀ : Pair → ℝ}
variable {x₀ y₀ x₁ y₁ x₂ y₂ X₀ Y₀ G₁ K₂ a₀ b₀ d₀' δ₀ : ℝ} {i₁ j₁ : ℕ}
variable {seq : ℕ → Velocity → ℝ} {times : ℕ → ℝ}

theorem flux (hx : 0 < x₀) (hy : 0 < y₀) (δ : ℝ) :
    δ * |x₀-y₀| ≤ (x₀-y₀)*(log x₀-log y₀) + (x₀+y₀)*δ^2 := by
  have ht (r : ℝ) := log_flux_square hx hy r
  rcases le_total y₀ x₀ with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    have hh := ht (-δ)
    rw [log_div hy.ne' hx.ne',neg_sq] at hh
    linarith only [hh]
  rw [abs_of_nonpos (sub_nonpos.mpr h)]
  have hh := ht δ
  rw [log_div hy.ne' hx.ne'] at hh
  linarith only [hh]

theorem split_scalar (hx : 0 < x₀) (hy : 0 < y₀) (hd : 0 < δ)
    (hm : m ∈ Icc (0:ℝ) 1) (hk : 1-m ≤ K*δ) :
    |x₀-y₀| ≤ m*(x₀+y₀) + δ*(x₀+y₀) + K*((x₀-y₀)*(log x₀-log y₀)) := by
  have h := flux hx hy δ
  have hi : 0 ≤ (x₀-y₀)*(log x₀-log y₀) := by simpa using flux hx hy 0
  have hh : |x₀-y₀| ≤ x₀+y₀ := abs_le.mpr ⟨by linarith only [hx],by linarith only [hy]⟩
  have he := mul_le_mul_of_nonneg_left hh hm.1
  have hs := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hm.2)
  have ht := mul_le_mul_of_nonneg_right hk hi
  apply (mul_le_mul_iff_right₀ hd).mp
  linarith only [hs,ht,mul_le_mul_of_nonneg_left he hd.le,
    mul_nonneg (mul_nonneg hm.1 (add_nonneg hx.le hy.le)) (sq_nonneg δ)]

end Relaxation

end FengWangKac.Boltzmann
