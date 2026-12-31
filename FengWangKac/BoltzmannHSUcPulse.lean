import FengWangKac.BoltzmannHSUcCoefficients

/-! # Pointwise maximum inequality for the mixed collision quotient -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Appendix.ClassicalUpgrade
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {v w x y z ξ η ξ' η' : Velocity} {f g : Velocity → ℝ}
variable {u : ℝ → Velocity → ℝ} {H J : ℝ → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ} {b : Angular} {X : Spin}
variable {p q p' q' : ℝ}

open Decay
variable {G : ℝ}

structure Steps (ξ η : Velocity) (p q p' q' δ : ℝ) : Prop where
  unit : δ ≤ 1
  left : ‖ξ‖ ≤ 1
  right : ‖η‖ ≤ 1
  first : p ∈ Ioc 0 δ
  second : q ∈ Ioc 0 δ
  third : p' ∈ Ioc 0 δ
  fourth : q' ∈ Ioc 0 δ

theorem Steps.swap (h : Steps ξ η p q p' q' δ) : Steps ξ η p' q' p q δ :=
  ⟨h.unit,h.left,h.right,h.third,h.fourth,h.first,h.second⟩

theorem Steps.pos (h : Steps ξ η p q p' q' δ) : 0 < δ :=
  h.first.1.trans_le h.first.2

def gap (ξ η : Velocity) (p q p' q' : ℝ) (f : Velocity → ℝ) (v : Velocity) :=
  mixed ξ η p q f v - mixed ξ η p' q' f v

theorem gap_swap (ξ η : Velocity) (p q p' q' : ℝ) (f : Velocity → ℝ) (v : Velocity) :
    gap ξ η p' q' p q f v = - gap ξ η p q p' q' f v := by
  unfold gap
  rw [neg_sub]

def allowance (M B δ s : ℝ) (X : Spin) (w : Velocity) (u : ℝ) :=
  (2*B*M*s + 68*M^2*min s δ)*(size X * tail 8 w) + 4*M*s*(size X * |u|)

set_option maxHeartbeats 500000 in
theorem Move.pulse_bound (h : Move G y s X) (hs : s ≤ 2) (hG : 1 ≤ G) (hf : Control f M)
    (hn : ∀ w, 0 ≤ f w) (hu : Second 8 f M) (he : Steps ξ η p q p' q' δ)
    (hb : 0 ≤ B) (hv : gap ξ η p q p' q' f v ≤ B)
    (hm : ∀ w, gap ξ η p q p' q' f w ≤ gap ξ η p q p' q' f v) (z : Velocity) :
    gap ξ η p q p' q' (pulse G y z f) v ≤
      allowance M B δ s X (v+z) (gap ξ η p q p' q' f (v+z)) := by
  have h₁ := h.principal hG hf.base (hn (v+z)) _ _ hv hb hm
  have h₂ := h.cross hs hf he.unit he.left he.right
    he.first he.second he.third he.fourth v (v+z)
  have h₃ := h.cross hs hf he.unit he.right he.left
    he.second he.first he.fourth he.third v (v+z)
  have hi {x y : ℝ} (hx : x ∈ Ioc 0 δ) (hy : y ∈ Ioc 0 δ) :
      ‖x • ξ + y • η‖ ≤ 2*δ :=
    (norm_add_le _ _).trans ((add_le_add
      ((displacement he.left hx.1.le).trans hx.2)
      ((displacement he.right hy.1.le).trans hy.2)).trans_eq (two_mul δ).symm)
  have h₄ := h.partner hf.base he.pos.le (hi he.first he.second) (hi he.third he.fourth)
    (mixed ξ η p q f) (mixed ξ η p' q' f)
    (mixed_bound hu he.left he.right (short he.first he.unit) (short he.second he.unit) (v+z)) v
  unfold gap allowance
  rw [pulse_expand,pulse_expand,
    add_assoc v (p • ξ) (q • η),add_assoc v (p' • ξ) (q' • η)]
  linarith only [h₁,(le_abs_self _).trans h₂,(le_abs_self _).trans h₃,h₄]

end Appendix.ClassicalUpgrade
end FengWangKac.Boltzmann
