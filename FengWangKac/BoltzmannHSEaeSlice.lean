import FengWangKac.BoltzmannHSEaeCover

/-! # Local spatial estimates and the globally integrable time coefficient -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LocalMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}

def power22 (f : Velocity → ℝ) (v : Velocity) := (1+‖v‖)^22*f v

structure Slice (f : Velocity → ℝ) (ν₀ X B P : ℝ) : Prop where
  positive : 0 < ν₀
  below : ν₀ < 1/2
  high : 1 ≤ X
  factor : (2+X)^22 ≤ B
  time : 1 ≤ P
  basic : Density f
  weight : Expected volume (power22 f) B
  ball : ∀ y : Velocity, ∀ r > (0:ℝ), (∫ v in closedBall y r, f v) ≤ B*r^2
  riesz : ∀ y : Velocity, Expected volume (weightedMass f y ν₀) (P*(1+‖y‖)^22)

namespace Slice
variable (hf : Slice f ν₀ X B P)
include hf

theorem one : 1 ≤ B :=
  (one_le_pow₀ (by linarith [hf.high] : 1 ≤ 2+X)).trans hf.factor

theorem near (hy : ‖y‖ ≤ X+1) :
    Expected volume (weightedMass f y ν₀) (B*P) := by
  apply (hf.riesz y).trans
  have := hf.time
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right
    ((pow_le_pow_left₀ (by positivity : 0 ≤ 1+‖y‖) (by linarith : 1+‖y‖ ≤ 2+X) 22).trans
      hf.factor) (by linarith)

theorem weighted_nn (y v : Velocity) : 0 ≤ weightedMass f y ν₀ v :=
  mul_nonneg (hf.basic.nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)

theorem within (hr : 0 < r) (y : Velocity) :
    (∫ v in closedBall y r, f v) ≤ P*(1+‖y‖)^22 * r^(2+ν₀) := by
  have hν := hf.positive
  have h₁ := hf.riesz y
  rw [← integral_indicator measurableSet_closedBall]
  refine le_trans (integral_mono_ae (hf.basic.integrable.indicator measurableSet_closedBall)
    (h₁.integrable.mul_const (r^(2+ν₀))) ?_) ?_
  · have he : ∀ᵐ v : Velocity ∂volume, v ≠ y := by simp [ae_iff]
    filter_upwards [he] with v hv
    by_cases hx : v ∈ closedBall y r
    · rw [indicator_of_mem hx,weightedMass,mul_assoc]
      rw [mem_closedBall,dist_eq_norm] at hx
      have hz := norm_pos_iff.mpr (sub_ne_zero.mpr hv)
      apply le_mul_of_one_le_right (hf.basic.nonneg _)
      have ht := Real.rpow_le_rpow_of_nonpos hz hx (by linarith : -(2+ν₀) ≤ 0)
      refine le_trans ?_ (mul_le_mul_of_nonneg_right ht
        (by positivity : 0 ≤ r^(2+ν₀)))
      rw [← Real.rpow_add hr,neg_add_cancel,Real.rpow_zero]
    rw [indicator_of_notMem hx]
    exact mul_nonneg (hf.weighted_nn _ _) (by positivity)
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right h₁.le (by positivity)

theorem sample_upper (hr : 0 < r) (y : Velocity) :
    sample (cone r) f y ≤ 4*B*r^2 :=
  (le_abs_self _).trans (((probe_cone hr).le hf.basic y).trans
    ((hf.ball y (2*r) (by positivity)).trans_eq (by ring)))

theorem peak_ball (hr : 0 < r) (hL : 1 ≤ L) (hp : Peak X ν₀ r f M) (x : Velocity) :
    localizer X x * (∫ v in closedBall x (L*r), f v) ≤
      128*L^3*(M*r^(2+ν₀) + 8*B*L*r^3) := by
  refine cover hf.basic hr hL (loc_mem _ _).1 fun y hy => ?_
  rw [mem_closedBall,dist_comm,dist_eq_norm] at hy
  have h₁ := mul_le_mul_of_nonneg_right (loc_shift X x y) (sample_nn hf.basic hr y)
  rw [add_mul] at h₁
  refine h₁.trans (add_le_add (hp y) ?_)
  exact (mul_le_mul hy (hf.sample_upper hr y) (sample_nn hf.basic hr y)
    (by have := zero_lt_one.trans_le hL; positivity)).trans_eq (by ring)

end Slice

end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
