import FengWangKac.BoltzmannFifthMirror

/-! # Radial gain and Hardy error for the fifth moment -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Late
open JointEntropyPair Sharp Sums InformationTheory LongTime Relaxation Appendix

variable {n k m : ℕ} {i j : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {p : Pair} {σ : Direction} {V : Configuration n} {F G : Configuration n → ℝ}
variable {x y z h X Y S I : ℝ} {Z : ∀ n, ℝ → State n}
variable {μ : Measure Velocity} {seq : ℕ → Velocity → ℝ} {φ : ℕ → ℕ}
variable {ξ η : Velocity} {ρ κ : ℝ} {ι : Type*}

def price (γ x y r : ℝ) := 32 * (x^2*y^2 + (x^2+y^2)*(r^2)⁻¹) -
  (x^(5+γ) + y^(5+γ))/64

theorem price_swap (γ x y r : ℝ) : price γ x y r = price γ y x r := by unfold price; ring

theorem price_large (hγ : VerySoft γ) (hx : 0 < X) (hy : 0 ≤ Y)
    (hl : Y ≤ X) (hr : 0 < r) (hs : r ≤ 2*X) :
    r^γ * (-(X^5/4)) ≤ price γ X Y r := by
  have hw := Real.rpow_le_rpow_of_nonpos hr hs hγ.nonpos
  rw [Real.mul_rpow zero_le_two hx.le] at hw
  have h₂ : 1/8 ≤ (2:ℝ) ^ γ := by
    refine le_trans (b := (2:ℝ)^(-(3:ℝ))) ?_
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hγ.1.le)
    rw [Real.rpow_neg zero_le_two,show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    norm_num
  have h₃ := (mul_le_mul_of_nonneg_right h₂ (Real.rpow_nonneg hx.le γ)).trans hw
  have ha : 0 ≤ 5+γ := by linarith only [hγ.1]
  have ht := Real.rpow_le_rpow hy hl ha
  unfold price
  have he : X^(5+γ) = X^5 * X^γ := by
    rw [Real.rpow_add hx,show (5:ℝ) = ((5:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  rw [he] at ht ⊢
  have hp : 0 ≤ X^2*Y^2 + (X^2+Y^2)*(r^2)⁻¹ := by positivity
  linarith only [mul_le_mul_of_nonneg_right h₃ (pow_pos hx 5).le,ht,hp]

theorem hardy_price (hγ : VerySoft γ) (hx : 1 ≤ X) (r : ℝ) (hr : 0 ≤ r) :
    X * (r^γ*r^2) ≤ X^2 + (r^2)⁻¹ := by
  have hu := ParticleFI.Marginal.square_rate hγ hr
  nlinarith only [hu,sq_nonneg (X - r^γ*r^2),inv_nonneg.mpr (sq_nonneg r),
    one_le_pow₀ hx (n := 2)]

theorem price_small (hγ : VerySoft γ) (hy : 1 ≤ Y) (hl : Y ≤ X)
    (hx : X ≤ 8*Y) (hr : 0 ≤ r) :
    16*X*Y^2*(r^γ*r^2) ≤ price γ X Y r := by
  have hX := hy.trans hl
  have ha : 0 ≤ 5+γ := by linarith only [hγ.1]
  have ht := Real.rpow_le_rpow (zero_le_one.trans hy) hl ha
  have hb : X^(5+γ) ≤ X^3 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hX (by push_cast;linarith only [hγ.2])
  have hc : X^3 ≤ 8*X^2*Y^2 := by
    have he : X ≤ 8*Y^2 := hx.trans (by nlinarith)
    linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg X)]
  have hd := mul_le_mul_of_nonneg_left (hardy_price hγ hX r hr) (sq_nonneg Y)
  have hp : 0 ≤ X^2*(r^2)⁻¹ := by positivity
  have hq : 0 ≤ Y^2*(r^2)⁻¹ := by positivity
  unfold price
  linarith only [ht,hb,hc,hd,hp,hq,mul_nonneg (sq_nonneg X) (sq_nonneg Y)]

end Late
end FengWangKac.Boltzmann
