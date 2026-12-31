import FengWangKac.BoltzmannWFIEstimate
import FengWangKac.BoltzmannHSLxErrors

/-! # Paying the radial weight derivative with collision mismatch -/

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
namespace Weighted

def payment (f : Velocity → ℝ) (p q : Pair) :=
  pairSize p^2 * speed p * scoreSq f p * chord p q

theorem payment_nonneg (f : Velocity → ℝ) (p q : Pair) : 0 ≤ payment f p q :=
  mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (speed_nonneg _)) (scoreSq_nonneg _ _))
    (norm_nonneg _)

theorem transport_payment (f : Velocity → ℝ) (hc : center q₀ = center p)
    (hr : speed q₀ = speed p) (he : energy q₀ = energy p) :
    transportError f p q₀ ≤ 18 * payment f p q₀ := by
  have h := (le_abs_self _).trans (transport_size f hc hr he)
  have hi : √(pairSize p) ≤ pairSize p := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨(pairSize_pos p).le,by nlinarith [pairSize_one p]⟩
  have hd : 0 ≤ chord p q₀ := norm_nonneg _
  have hh := mul_le_mul_of_nonneg_right hi
    (mul_nonneg (mul_nonneg (mul_nonneg (pairSize_pos p).le (speed_nonneg p)) hd)
      (scoreSq_nonneg f p))
  unfold price at h
  unfold payment
  linarith only [hh,h]

theorem scalar_young (hM : 0 ≤ M) (hr : 0 < r) (d t : ℝ) :
    2*M*√M*d*t ≤ M/r * d^2 + M^2*r*t^2 := by
  apply le_of_mul_le_mul_right _ hr
  have hh := sq_nonneg (√M*d - M*r*t)
  rw [sub_sq,mul_pow,Real.sq_sqrt hM] at hh
  have he : M/r*r = M := div_mul_cancel₀ _ hr.ne'
  linarith only [hh,congrArg (fun y => y*d^2) he]

theorem slope_bound (hγ : VerySoft γ) (f : Velocity → ℝ) (hc : center q₀ = center p)
    (hr : speed q₀ = speed p) (he : energy q₀ = energy p) (hp : 0 < speed p) (t : ℝ) :
    2 * (γ/speed p*t) * slopeError f p q₀ ≤
      36 * (pairSize p / speed p * t^2 + payment f p q₀) := by
  have h₀ : 0 ≤ chord p q₀ := norm_nonneg _
  have hh := slope_size f hc hr he
  have hm : |γ| ≤ 3 := abs_le.mpr ⟨hγ.1.le,by linarith only [hγ.2]⟩
  have hi : |γ/speed p*t| ≤ 3 / speed p * |t| := by
    rw [abs_mul,abs_div,abs_of_pos hp]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hm hp.le) (abs_nonneg _)
  have hj := mul_le_mul hi hh (abs_nonneg _) (by positivity)
  rw [← abs_mul] at hj
  have ht := (le_abs_self _).trans hj
  have hy := scalar_young (pairSize_pos p).le hp |t| (size f p)
  rw [sq_abs] at hy
  have hz := mul_le_mul_of_nonneg_right hy h₀
  have h₁ := mul_le_mul_of_nonneg_right (chord_le p q₀)
    (mul_nonneg (div_nonneg (pairSize_pos p).le hp.le) (sq_nonneg t))
  have h₂ := mul_le_mul_of_nonneg_left (size_sq f p)
    (show 0 ≤ pairSize p^2 * speed p * chord p q₀ by positivity)
  unfold price at ht
  rw [div_mul_eq_mul_div 3,div_mul_eq_mul_div (3*|t|)] at ht
  have h₃ : 3 * |t| * (3 * (2 * pairSize p * √(pairSize p) * speed p) * chord p q₀ * size f p)
      / speed p = 18*pairSize p*√(pairSize p)* |t| * chord p q₀*size f p := by
    field_simp
    ring
  rw [h₃] at ht
  unfold payment
  linarith only [ht,hz,h₁,h₂]

end Weighted
end Fisher
end FengWangKac.Boltzmann
