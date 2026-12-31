import FengWangKac.BoltzmannHSUcProduct

/-! # Control of the shifted collision response at small angles -/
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

def size (X : Spin) := 1 + |X.1|

theorem size_one (X : Spin) : 1 ≤ size X := le_add_of_nonneg_right (abs_nonneg _)

theorem size_pos (X : Spin) : 0 < size X := zero_lt_one.trans_le (size_one X)

theorem Move.bound (h : Move G y s X) (hf : Profile f M) (v : Velocity) :
    |response G y f v| ≤ 4*M*s*size X := by
  have he : response G y f v = (G-1)*f v + G*(f (v+y)-f v) := by
    unfold response; ring
  have hs := h.nonneg
  have hl := hf.lip v (v+y)
  rw [add_sub_cancel_left] at hl
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg h.factor.1]
  have h₁ := mul_le_mul h.defect (hf.bound v) (abs_nonneg _) (by positivity)
  have h₂ := mul_le_mul h.factor.2 (hl.trans (mul_le_mul_of_nonneg_left h.jump hf.nonneg))
    (abs_nonneg _) zero_le_two
  unfold size
  linarith only [h₁,h₂,mul_nonneg hf.nonneg hs]

theorem Move.compare (h : Move G y s X) (hf : Profile f M) (hg : Profile g M)
    (hδ : 0 ≤ δ) (hi : ∀ v, |f (v+x) - g (v+z)| ≤ 4*M*δ) (v : Velocity) :
    |response G y f (v+x) - response G y g (v+z)| ≤ 12*M*min s δ*size X := by
  have hm := hf.nonneg
  have hs := h.nonneg
  have hx := size_pos X
  rcases le_total s δ with hw|hw
  · rw [min_eq_left hw]
    exact (abs_sub _ _).trans ((add_le_add (h.bound hf _) (h.bound hg _)).trans
      (by linarith only [show 0 ≤ M*s*size X by positivity]))
  rw [min_eq_right hw]
  have he : response G y f (v+x) - response G y g (v+z) =
      G*(f (v+y+x)-g (v+y+z)) - (f (v+x)-g (v+z)) := by
    unfold response
    rw [add_right_comm v x y,add_right_comm v z y]
    ring
  rw [he]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_nonneg h.factor.1]
  refine (add_le_add (mul_le_mul h.factor.2 (hi _) (abs_nonneg _) zero_le_two)
    (hi _)).trans ?_
  rw [show 2 * (4*M*δ) + 4*M*δ = 12*M*δ by ring]
  exact le_mul_of_one_le_right (by positivity) (size_one X)

theorem Move.cross (h : Move G y s X) (hs : s ≤ 2) (hf : Control f M)
    (hδ : δ ≤ 1) (hξ : ‖ξ‖ ≤ 1) (hη : ‖η‖ ≤ 1)
    (hp : p ∈ Ioc 0 δ) (hq : q ∈ Ioc 0 δ)
    (hp' : p' ∈ Ioc 0 δ) (hq' : q' ∈ Ioc 0 δ) (v w : Velocity) :
    |response G y (diff ξ p f) (v+q • η) * diff η q f w -
      response G y (diff ξ p' f) (v+q' • η) * diff η q' f w| ≤
    28*M^2*min s δ*(size X * tail 8 w) := by
  have hd := hp.1.le.trans hp.2
  have hi := hf.step hξ (short hp hδ)
  have hj := hf.step hξ (short hp' hδ)
  have hh := h.compare hi hj hd (hf.shift hδ hξ hp hp'
    ((displacement hη hq.1.le).trans hq.2)
    ((displacement hη hq'.1.le).trans hq'.2)) v
  have hm := hf.pos
  have ht := tail_pos 8 w
  have hx := size_pos X
  have h₀ := h.nonneg
  have hsδ : s*δ ≤ 2*min s δ := by
    rcases le_total s δ with hu|hu
    · rw [min_eq_left hu]
      linarith [mul_le_of_le_one_right h₀ hδ]
    rw [min_eq_right hu]
    exact mul_le_mul_of_nonneg_right hs hd
  let U := response G y (diff ξ p f) (v+q • η)
  let V := response G y (diff ξ p' f) (v+q' • η)
  change |U * diff η q f w - V * diff η q' f w| ≤ _
  rw [show U * diff η q f w - V * diff η q' f w =
    (U-V)*diff η q f w + V*(diff η q f w - diff η q' f w) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  have h₁ := mul_le_mul hh ((hf.step hη (short hq hδ)).value w) (abs_nonneg _) (by positivity)
  have h₂ := mul_le_mul (h.bound hj (v+q' • η)) (hf.compare hδ hη hq hq' w)
    (abs_nonneg _) (by positivity)
  unfold U V
  linarith only [h₁,h₂,
    mul_le_mul_of_nonneg_right hsδ (show 0 ≤ 8*M^2*size X*tail 8 w by positivity)]

end Appendix.ClassicalUpgrade
end FengWangKac.Boltzmann
