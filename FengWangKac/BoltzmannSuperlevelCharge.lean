import FengWangKac.BoltzmannSuperlevelScale
import FengWangKac.BoltzmannSuperlevelDescent

/-! # A level with slow decay would exceed the available angular budget -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace Superlevel
open Appendix.Regularized Fisher.LocalCap Comparison
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {Z H : ℝ → ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y h j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}
variable {B₂ B₃ Bₙ H₀ C₀ L₀ D₀ U₀ K₀ K₁ K₂ m₀ ℓ a₀ a₁ a₂ δ₀ ρ₀ τ₁ μ₀ Λ₀ : ℝ}
variable {k p q : ℕ}
variable {R₀ R₁ C₁ d₀ d₁ z₀ z₁ Y₀ Y₁ P₀ P₁ N₀ N₁ b₀ b₁ t₁ : ℝ}

theorem Schedule.large (h : Schedule b ν₀ l R K B d k p U L M)
    (hx : 1 ≤ X) (hl : 0 < l) :
    2 * retention R (U*X) * ((16*b.betaTwo*K+4/d)*(X/X^p)) <
      bandCost l 1 ν₀ * ((L*X^k)⁻¹)⁻¹ ^ ν₀ * (1/(2*(2*X)^p)) := by
  have hL : 0 < L := by linarith [h.narrow]
  have hx' := zero_lt_one.trans_le hx
  have hp := bandCost_pos hl one_pos ν₀
  have h₁ : X^4 ≤ (X^k)^ν₀ := by
    rw [← Real.rpow_natCast_mul hx'.le,← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx (by push_cast; exact h.exponent)
  rw [inv_inv,Real.mul_rpow hL.le (by positivity),← mul_assoc (bandCost l 1 ν₀)]
  have hh := mul_lt_mul_of_pos_right h.dominates
    (by positivity : 0 < X^4/(2*2^p*X^p))
  refine lt_of_eq_of_lt ?_ (hh.trans_le ?_)
  · unfold retention
    field_simp
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h₁ (show 0 ≤ bandCost l 1 ν₀ * L^ν₀ by positivity))
    (by positivity))
  rw [mul_pow (2:ℝ) X]
  ring

theorem Schedule.price_bound (h : Schedule b ν₀ l R K B d k p U L M)
    (hx : 1 ≤ X) (ha : a ≤ 2*M) (hy : M/(2*X)*Y ≤ 1/X^p)
    (hY : 0 ≤ Y) (hv : -(2/d*(X/X^p)) ≤ z) :
    4*b.betaTwo*K*(a*Y)-2*z ≤ (16*b.betaTwo*K+4/d)*(X/X^p) := by
  have hb := b.second_pos
  have hK := h.coefficient
  have hx' := zero_lt_one.trans_le hx
  have hh : a*Y ≤ 4*(X/X^p) := by
    refine (mul_le_mul_of_nonneg_right ha hY).trans ?_
    field_simp at hy ⊢
    linarith only [hy]
  rw [show 4/d = 2*(2/d) by ring]
  linarith only [mul_le_mul_of_nonneg_left hh
    (by positivity : 0 ≤ 4*b.betaTwo*K),hv]

theorem Schedule.drop (h : Schedule b ν₀ l R K B d k p U L M)
    (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hx : 1 ≤ X) (ha : 0 < a) (hu : a ≤ 2*M) (ht : 0 ≤ t)
    (hc : Control (u t) γ R K) (hw : Expected volume (Relaxation.weight p (u t)) B)
    (hy : M/(2*X)*size a (u t) ≤ 1/X^p)
    (htail : 1/(2*X)^p ≤ tail a (u t)) :
    applyGate a (u t) (flux b γ (u t)) < -(2/d*(X/X^p)) := by
  by_contra! hv
  have hL : 0 < L := by linarith only [h.narrow]
  have hx' := zero_lt_one.trans_le hx
  have hz := h.price_bound hx hu hy (size_nn _ _) hv
  have he := (pay_of_bound hc.density S.soft hb.folded ha (hl.difference_integrable ht)
    hc.potential hc.price).trans hz
  have hU : 1 ≤ U*X := one_le_mul_of_one_le_of_one_le h.wide hx
  exact (h.large hx hb.lower_pos).not_ge (hc.band_lower hb ha (by positivity)
    (h.fits hx) (h.small hx hy) hU hw he (by positivity)
    ((h.far_error hx).trans htail))

end Superlevel
end FengWangKac.Boltzmann.Continuation.Viscosity
