import FengWangKac.LandauCutBlend

/-! # The lower jet pays for positive-time smoothing of the next jet -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac
namespace Landau
open Bernstein Higher HigherBernstein

variable {t T s τ r K M C c B L R A d m α β δ ε η a₀ b₀ y₀ X Y U V : ℝ}
variable {v w x y z p q ξ ζ : Velocity} {f g h ψ : Velocity → ℝ}
variable {u b l : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
variable {S : DiffusionFrame} {a : InitialBounds} {i j k : Fin 3}
variable {I J : Word} {n N k₀ m₀ j₀ i₀ : ℕ} {P Q : ℝ → ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace Cut

open Walk
variable {seq : ℕ → Velocity → ℝ} {φ : ℕ → ℕ} {ι : Type*} [Fintype ι]

def growthCost (T C c A : ℝ) := T*C + balance T C c * C * (A+1)

theorem growthCost_pos (ht : 0 < T) (hC : 0 < C) (hc : 0 < c) (ha : 0 < A) :
    0 < growthCost T C c A := by
  have := balance_pos ht hC hc
  unfold growthCost
  positivity

theorem blend_growth (hT : 0 < T) (ht : t ∈ Icc 0 T) (hc : 0 < c)
    (hK : 0 < K) (hC : 0 < C) (ha : 0 < A) (hf : ContDiff ℝ ∞ f)
    (hs : frameTrace S ≤ L) (he : Coercive c x S)
    (hl : Localizer K 1 S (bernsteinCutoff r) x)
    (hu : Localizer K (bernsteinCutoff r x * weight 2 x) S (topCutoff r) x)
    (hb : orderedSquare n f x ≤ A * weight (m₀+m₀) x)
    (h₁ : Dissipates n m₀ C 1 S f g x) (h₂ : Dissipates (n+1) m₀ C 1 S f g x) :
    Growth (m₀+m₀) (growthCost T (C+9*K) c A) L
      (blend n r (balance T (C+9*K) c) t f) x
      (blendRate n r (balance T (C+9*K) c) t f g x) := by
  let D := C+9*K
  have hD : 0 < D := by unfold D; positivity
  have hd := balance_pos hT hD hc
  have hz := growthCost_pos hT hD hc ha
  have h := mul_le_mul_of_nonneg_left
    (h₁.localize hC hl hK (bernsteinCutoff_smooth r) hf) hd.le
  have h' := mul_le_mul_of_nonneg_left (h₂.localize hC hu hK (top_smooth r) hf) ht.1
  have h₃ := balance_absorb ht hT hD hc hl.pos.le hu.le (weight_pos 2 x)
    (square_nonneg (n+1) f x) (he.smoothing hc n f)
  have h₄ : t * (D * (bernsteinCutoff r x * weight 2 x) * weight m₀ x^2) ≤
      T * D * weight m₀ x^2 := by
    rw [mul_assoc T]
    have hj := (bernsteinCutoff_range r x).2
    have hi := weight_one 2 x
    have hh := weight_pos 2 x
    have hf' := hl.pos
    exact mul_le_mul ht.2 (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right hD.le ((mul_le_of_le_one_left hh.le hj).trans hi))
      (sq_nonneg _)) (by positivity) hT.le
  have h₅ := mul_nonneg ht.1 (mul_nonneg (half_pos hu.pos).le (energy_nonneg (n+1) S f x))
  rw [square_weight] at hb
  have h₆ := mul_le_mul_of_nonneg_left hb (show 0 ≤ balance T D c * D by positivity)
  refine ⟨S,1,hs,⟨zero_le_one,le_rfl⟩,?_⟩
  rw [one_mul,blend_laplace hf,square_weight]
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (blend_nonneg n hd.le ht.1 r f x)) hz.le))
  unfold blendRate growthCost
  dsimp only [D] at *
  linarith only [h,h',h₃,h₄,h₅,h₆]

end Cut

end Landau

end FengWangKac
