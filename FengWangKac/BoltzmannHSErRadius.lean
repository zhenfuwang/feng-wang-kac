import FengWangKac.BoltzmannHSErCosts

/-! # A coupling radius chosen at the Hölder maximum -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Partial
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P Q N G Z V σ d₀ p q τ₀ η₀ : ℝ}
open Fisher.LocalCap

open Appendix.Regularized Decay
variable {c₀ A₀ Λ : ℝ}
open Viscosity Appendix.ClassicalUpgrade
open Appendix.ClassicalUpgrade.HigherOrder
namespace Smoothing

variable {ν₁ μ α₀ Λ₀ W H : ℝ} {β₁ : ℝ → ℝ}
variable {ξ ξ' y₀ y₁ y₂ : Velocity} {J : Spin}
open Appendix.ClassicalUpgrade.HigherOrder.Spacetime
variable {xs ys zs : List Velocity} {i j' n' : ℕ}
def floorCost (c A : ℝ) := compactFloor c A * (Third.mass/2)

theorem floorCost_pos (hc : 0 < c) (A : ℝ) : 0 < floorCost c A :=
  mul_pos (compactFloor_pos hc A) (half_pos Third.mass_pos)

theorem width_ratio (hZ : 0 < Z) (hh : 0 < h) (d : ℝ) :
    h / width d Z h * Z^d = height d Z h / Z^d := by
  rw [width,scale,height,Real.rpow_sub hZ,Real.rpow_sub hh,Real.rpow_one,Real.rpow_one,
    show Z^(2*d) = (Z^d)^2 by rw [mul_comm,Real.rpow_mul hZ.le,Real.rpow_two]]
  field_simp

theorem narrow (hd : Margin d) (hh : h ∈ Ioc (0:ℝ) 1) (hz : 1 ≤ Z)
    (ht : 4 ≤ Z^d) : 2*width d Z h ≤ π/2 := by
  have hp := Real.rpow_le_rpow_of_exponent_le hz
    (show d ≤ 1-2*d by linarith [hd.upper])
  have hs : 4 ≤ scale d Z := ht.trans hp
  have h₁ : (scale d Z)⁻¹ ≤ 4⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num) hs
  have h₂ := Real.rpow_le_one hh.1.le hh.2 hd.pos.le
  have h₃ := mul_le_mul h₁ h₂ (Real.rpow_nonneg hh.1.le d) (by norm_num)
  unfold width
  have h₄ := sin_le (Real.pi_div_two_pos.le)
  rw [Real.sin_pi_div_two] at h₄
  linarith only [h₃,h₄]

def startCost (R : ℝ) := max 4 (max (4*R) (16384*R*polynomialMass/Third.mass))

theorem comparison_width (hd : Margin d) (hh : h ∈ Ioc (0:ℝ) 1)
    (hz : 1 ≤ Z) (ht : startCost R ≤ Z^d)
    (hu : ∀ w, |g w| ≤ R*Z^d) (he : inc ξ g v = height d Z h) :
    2*width d Z h ≤ π/2 ∧ 2*h ≤ width d Z h ∧
      8192*(h/width d Z h)*(R*Z^d)*polynomialMass ≤ Third.mass/2 * height d Z h := by
  have hZ := zero_lt_one.trans_le hz
  have hm := height_pos hZ hh.1 d
  have hw := width_pos hZ hh.1 d
  have hr := width_ratio hZ hh.1 d
  have h₀ : 0 < Z^d := by positivity
  rw [startCost,max_le_iff,max_le_iff] at ht
  have hi : height d Z h ≤ 2*R*Z^d := by
    rw [← he]
    exact (le_abs_self _).trans ((abs_sub _ _).trans
      ((add_le_add (hu _) (hu _)).trans_eq (by ring)))
  refine ⟨narrow hd hh hz ht.1,?_,?_⟩
  · have hl : 2*(h / width d Z h)*Z^d ≤ Z^d := by
      rw [mul_assoc,hr,← mul_div_assoc,div_le_iff₀ h₀]
      linarith only [hi,mul_le_mul_of_nonneg_right ht.2.1 h₀.le]
    have ha := le_of_mul_le_mul_right (hl.trans_eq (one_mul _).symm) h₀
    rw [← mul_div_assoc,div_le_iff₀ hw,one_mul] at ha
    exact ha
  calc
    _ = 8192*R*polynomialMass * (h/width d Z h * Z^d) := by ring
    _ ≤ Third.mass/2 * height d Z h := by
      rw [hr,← mul_div_assoc,div_le_iff₀ h₀]
      have ha := (div_le_iff₀ Third.mass_pos).mp ht.2.2
      linarith only [mul_le_mul_of_nonneg_right ha hm.le]


end Smoothing

end FengWangKac.Boltzmann.Continuation.Partial
