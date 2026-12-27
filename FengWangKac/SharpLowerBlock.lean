import FengWangKac.SharpLowerKinetic
import FengWangKac.SharpLowerDistance

/-!
# A quadratic test for all block sizes

Subtracting the same-particle term at one distinguished label removes
the diagonal part in expectation by exchangeability. This leaves only
the off-diagonal covariance.
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ContDiff Topology InnerProductSpace
namespace FengWangKac.Sharp.Lower

variable {n k : ℕ} {F G X Y : Configuration n → ℝ} {a B C D M : ℝ}
open Rosenthal Ghost
variable {r : ℕ} {p l L : ℝ} {f : Velocity → ℝ}
open DualFlux
variable {A : Velocity →L[ℝ] Velocity}

def cross (A : Velocity →L[ℝ] Velocity) (i : Fin n) (V : Configuration n) :=
  block A V - diagonal A i V

theorem continuous_cross (A : Velocity →L[ℝ] Velocity) (i : Fin n) :
    Continuous (cross A i) := (continuous_block A).sub (continuous_diagonal A i)

def blockCost (A : Velocity →L[ℝ] Velocity) (l L : ℝ) (r : ℕ) :=
  ‖A‖ * (copyCost r * normCost l L r + normCost l L r)

theorem block_moment (hl : 0 < l) (hL : 0 < L) (hr : 0 < r)
    (hf : GaussianProfile l L f) (hm : (∫ v, f v • v) = 0)
    (A : Velocity →L[ℝ] Velocity) (i : Fin n) (hX : Measurable X)
    (hb : ∀ V, |X V| ≤ |block A V| + |diagonal A i V|) :
    Ghost.Moment (law (hf.toPositiveDensity.law : Measure Velocity) n) r
      (fun V => |X V|) (blockCost A l L r) := by
  have hn := Fin.pos i
  have h₁ := momentum_moment hn hl hL hr hf hm
  have h₂ := (norm_moment hl hL hr hf).pull
    (measurePreserving_eval (fun _ : Fin n => (hf.toPositiveDensity.law : Measure Velocity)) i)
  have he := (h₁.add h₂ hr).scale_left (norm_nonneg A)
  refine he.of_le (by simpa only [Real.norm_eq_abs] using hX.norm.aemeasurable) (ae_of_all _ fun V => abs_nonneg _) ?_
  filter_upwards with V
  refine (hb V).trans ?_
  rw [mul_add]
  refine add_le_add ?_ (quad_bound A (V i))
  rw [block,abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n),← mul_div_assoc]
  exact div_le_div_of_nonneg_right (quad_bound _ _) (Nat.cast_nonneg _)

theorem block_fourth (hl : 0 < l) (hL : 0 < L) (hr : 0 < r)
    (hf : GaussianProfile l L f) (hm : (∫ v, f v • v) = 0)
    (A : Velocity →L[ℝ] Velocity) (i : Fin n) (hX : Measurable X)
    (hb : ∀ V, |X V| ≤ |block A V| + |diagonal A i V|) :
    Ghost.Moment (law (hf.toPositiveDensity.law : Measure Velocity) n) r
      (fun V => X V ^ 4) (blockCost A l L (r*2*2)^4) := by
  have h := block_moment hl hL (by positivity : 0 < r*2*2) hf hm A i hX hb
  have h₂ := h.cauchy h
  have h₄ := h₂.cauchy h₂
  rw [show blockCost A l L (r*2*2) ^ 4 =
    blockCost A l L (r*2*2) * blockCost A l L (r*2*2) *
      (blockCost A l L (r*2*2) * blockCost A l L (r*2*2)) by ring]
  refine h₄.congr (ae_of_all _ fun V => ?_)
  dsimp only
  rw [← sq,← sq,sq_abs]
  ring

theorem block_distance (hl : 0 < l) (hL : 0 < L) (hp : 1 < p) (hr : 0 < r)
    (hr' : p⁻¹ + (r:ℝ)⁻¹ ≤ 1) (hf : GaussianProfile l L f) (hm : (∫ v, f v • v) = 0)
    (h : EntropyPair F (tensorDensity f)) (hi : Integrable (powerDensity F (tensorDensity f) p))
    (hb : (∫ V, powerDensity F (tensorDensity f) p V) ≤ M)
    (A : Velocity →L[ℝ] Velocity) (i : Fin n) (hX : Measurable X)
    (hx : ∀ V, |X V| ≤ |block A V| + |diagonal A i V|)
    {s : ℝ} (hs : 0 < s) (ha : 0 < a) (hD : 0 ≤ D)
    (hd : totalEntropy F (tensorDensity f) ≤ D * s^2)
    (he : a * s ≤ |gap F (tensorDensity f) X|) :
    distanceConstant a D ((M+2)*blockCost A l L (r*2*2)^4) * s ≤
      ∫ V, |F V - tensorDensity f V| := by
  have hw := block_fourth hl hL hr hf hm A i hX hx
  obtain ⟨h₁,h₂⟩ := sum_moment hf.toPositiveDensity h hp hr hr' hi hb hw
  exact distance_of_gap hs ha hD h hX.aemeasurable h₁ hd h₂ he

end FengWangKac.Sharp.Lower
