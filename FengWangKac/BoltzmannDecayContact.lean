import FengWangKac.BoltzmannDecayGain

/-! # A second-order Gaussian bound at a minimum of the density difference -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


namespace Decay
open Sums
open scoped ContDiff
variable {b : Angular} {β : ℝ → ℝ} {γ C D A B K L M R r t s a c T θ l ν : ℝ}
variable {i j k m n : ℕ} {f g h u₀ : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {v w x y z δ η ξ ζ : Velocity} {p q : Pair} {σ : Direction} {W : Rate}
variable {F G H : Pair → ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {X Y : Spin} {R₀ D₀ M₀ L₀ K₀ A₀ C₀ : ℝ} {ρ : Measure ℝ}

def Contact (f : Velocity → ℝ) (c A : ℝ) (v : Velocity) : Prop :=
  ∀ y, f v - bell c A v ≤ f y - bell c A y

theorem gaussian_tangent (hc : 0 ≤ c) (A : ℝ) (v w : Velocity) :
    bell c A v * (1 + A*(‖v‖^2 - ‖w‖^2)) ≤ bell c A w := by
  have ha : 0 ≤ bell c A v := mul_nonneg hc (exp_pos _).le
  rw [add_comm]
  refine (mul_le_mul_of_nonneg_left (add_one_le_exp _) ha).trans_eq ?_
  rw [bell,bell,mul_assoc,← exp_add]
  congr 2
  ring

theorem gaussian_average (hc : 0 ≤ c) (A : ℝ) (v z : Velocity) :
    -(2*A*bell c A v)*‖z‖^2 ≤ bell c A (v+z) + bell c A (v-z) - 2*bell c A v := by
  have hp := gaussian_tangent hc A v (v+z)
  have hm := gaussian_tangent hc A v (v-z)
  rw [norm_add_sq_real] at hp
  rw [norm_sub_sq_real] at hm
  linarith only [hp,hm]

theorem Contact.average (h : Contact f c A v) (hc : 0 ≤ c) (z : Velocity) :
    -(2*A*bell c A v)*‖z‖^2 ≤ f (v+z) + f (v-z) - 2*f v := by
  linarith only [gaussian_average hc A v z,h (v+z),h (v-z)]

theorem recoil_sq (hs : FoldAngle s) (x : Spin) :
    ‖recoil s x‖^2 ≤ 4*sin s^2*spinWeight x := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (hs.recoil_le x) 2).trans ?_
  rw [mul_pow,sq_abs,mul_pow,spinWeight]
  linarith only [sq_nonneg (sin s)]

theorem Contact.reflected_lower (h : Contact f c A v) (hc : 0 ≤ c)
    (ha : 0 ≤ A) (hf : Background f L) (hs : FoldAngle s) (x : Spin) :
    -(8*A*bell c A v*sin s^2) * (spinWeight x*f (partner v x)) ≤ reflected f v s x := by
  have he : recoil (-s) x = -recoil s x := by
    rw [recoil,recoil,neg_div,Real.tan_neg,neg_smul]
  have hb : 0 ≤ bell c A v := mul_nonneg hc (exp_pos _).le
  have hi := h.average hc (recoil s x)
  have hj := mul_le_mul_of_nonneg_left (recoil_sq hs x)
    (mul_nonneg (mul_nonneg two_pos.le ha) hb)
  have hk : -(8*A*bell c A v*sin s^2)*spinWeight x ≤
      f (v+recoil s x) + f (v-recoil s x) - 2*f v := by linarith only [hi,hj]
  rw [reflected,moved,moved,incomingMass,he,← sub_eq_add_neg,← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hk (hf.nonneg (partner v x))).trans_eq (by ring)

end Decay

end FengWangKac.Boltzmann
