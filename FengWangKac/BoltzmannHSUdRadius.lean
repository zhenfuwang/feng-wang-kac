import FengWangKac.BoltzmannHSUdScale

/-! # Localization of a large third difference by Gaussian upper and lower bounds -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Appendix.ClassicalUpgrade.Third
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {v w x y z ξ η ξ' η' : Velocity} {f g : Velocity → ℝ}
variable {u : ℝ → Velocity → ℝ} {H J : ℝ → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ} {b : Angular} {X : Spin}
variable {p q p' q' : ℝ}

variable {h α μ σ : ℝ}

open Decay
def factor (ν₀ l c A : ℝ) :=
  l*2^(-1-ν₀) * (c*exp (-(2*A))) * (mass/2)

theorem factor_pos (hl : 0 < l) (hc : 0 < c) (ν₀ A : ℝ) :
    0 < factor ν₀ l c A := by
  have ht := mass_pos
  unfold factor
  positivity

structure Budget (b : Angular) (ν₀ l γ M T c C a A L B : ℝ) : Prop where
  positive : 0 < B
  spatial : T*gauss C a L ≤ B
  average : 8192*T*M*polynomialMass ≤ (mass/2)*B
  strict : 4*M + T*angularPrice b ν₀ γ M < factor ν₀ l c A*B

theorem budget (hb : PowerAngles b β ν₀ (π/2) l D) (hc : 0 < c)
    (γ M T C a A L : ℝ) :
    ∃ B, Budget b ν₀ l γ M T c C a A L B := by
  have ht := factor_pos hb.lower_pos hc ν₀ A
  have hm := half_pos mass_pos
  obtain ⟨B,hB⟩ := exists_gt (max (max (0:ℝ) (T*gauss C a L))
    (max ((8192*T*M*polynomialMass)/(mass/2))
      ((4*M + T*angularPrice b ν₀ γ M)/factor ν₀ l c A)))
  rcases max_lt_iff.mp hB with ⟨h₀,h₁⟩
  obtain ⟨hi,hj⟩ := max_lt_iff.mp h₀
  obtain ⟨hu,hv⟩ := max_lt_iff.mp h₁
  rw [div_lt_iff₀ hm,mul_comm B] at hu
  rw [div_lt_iff₀ ht,mul_comm B] at hv
  exact ⟨B,hi,hj.le,hu.le,hv⟩

theorem radius (hf : LogSlice f c C a A L) (m : Mesh x y z h) (ht : t ∈ Ioc 0 T)
    (hB : 0 < B) (hb : T*gauss C a L ≤ B)
    (hu : B*h^2*h^α < t*cube x y z f v) :
    (c*exp (-(2*A)))*h^(α*(32*A/a)) ≤ floor c A v := by
  have ht₀ := ht.1
  have hh₀ := m.scale.1
  have ha := hf.bounds.decay
  have hA := hf.bounds.exponent
  have hc := hf.bounds.lower_pos
  have hg : 0 ≤ gauss C a L := by
    have hi := gradientCost_nonneg hf.bounds.upper_pos ha hf.logControl.nonneg
    unfold gauss mixedCost
    positivity
  have hv := (le_abs_self _).trans (cube_gaussian hf m v)
  have hw := hu.trans_le (mul_le_mul_of_nonneg_left hv ht₀.le)
  unfold bell at hw
  have ht' := (mul_le_mul_of_nonneg_right ht.2 hg).trans hb
  have hx : h^α ≤ exp (-(a/16)*‖v‖^2) := by
    apply (mul_le_mul_iff_right₀ (show 0 < B*h^2 by positivity)).mp
    linarith only [hw,mul_le_mul_of_nonneg_right ht'
      (show 0 ≤ exp (-(a/16)*‖v‖^2)*h^2 by positivity)]
  rw [Real.rpow_mul hh₀.le]
  refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hx
    (by positivity : 0 ≤ 32*A/a)) (by positivity : 0 ≤ c*exp (-(2*A)))).trans_eq ?_
  rw [← Real.exp_mul,mul_assoc,← Real.exp_add,floor]
  congr 2
  field_simp
  ring

end Appendix.ClassicalUpgrade.Third
end FengWangKac.Boltzmann
