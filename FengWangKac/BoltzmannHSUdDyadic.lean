import FengWangKac.BoltzmannHSUdBarrier

/-! # Upgrading third differences to a summable dyadic difference of derivatives -/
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
theorem second_error (hf : Control f M) (hη : ‖η‖ ≤ 1)
    (hp : p ∈ Ioc 0 1) (x v : Velocity) :
    |inc x (inc x (fun w => fderiv ℝ f w η)) v -
      inc x (inc x (diff η p f)) v| ≤ 4*M*p := by
  have hM := hf.pos
  have hp₀ := hp.1
  have hi (w) := abs_le.mp ((hf.error hη hp w).trans
    (mul_le_of_le_one_right (by positivity) (tail_one _ _)))
  simp only [inc,abs_le]
  constructor <;> linarith only [hi v,hi (v+x),hi (v+x+x)]

theorem Modulus.second (hm : Modulus f α B) (hf : Control f M)
    (ha : 0 < α) (hh : Small h) (hx : ‖x‖ ≤ h) (hη : ‖η‖ ≤ 1) (v : Velocity) :
    |inc x (inc x (fun w => fderiv ℝ f w η)) v| ≤ (B+4*M)*h*h^(α/2) := by
  let p := h*h^(α/2)
  have hh₀ := hh.1.1
  have hp : 0 < p := by unfold p; positivity
  have hp' : p ≤ h := mul_le_of_le_one_right hh₀.le
    (Real.rpow_le_one hh₀.le hh.1.2 (by positivity))
  have hi := hm hh ⟨hh.1,hx,hx,(displacement hη hp.le).trans hp'⟩ v
  have he : inc x (inc x (diff η p f)) v = cube x x (p • η) f v / p := by
    simp only [cube,diff,inc,sub_div]
  have hu : |inc x (inc x (diff η p f)) v| ≤ B*p := by
    rw [he,abs_div,abs_of_pos hp,div_le_iff₀ hp]
    exact hi.trans_eq (by
      unfold p
      rw [show h^α = h^(α/2)*h^(α/2) by
        rw [← Real.rpow_add hh₀]; congr 1; ring]
      ring)
  have hj := second_error hf hη ⟨hp,hp'.trans hh.1.2⟩ x v
  unfold p at hj hu
  rw [abs_le] at hj hu ⊢
  constructor <;> linarith only [hj,hu]

theorem derivative_double (hf : ContDiff ℝ 1 f) (ξ η : Velocity) (v : Velocity) (h : ℝ) :
    fderiv ℝ (diff ξ h f) v η - fderiv ℝ (diff ξ (h/2) f) v η =
      inc ((h/2) • ξ) (inc ((h/2) • ξ) (fun w => fderiv ℝ f w η)) v / h := by
  rw [diff_derivative hf,diff_derivative hf]
  have he : v + (h/2) • ξ + (h/2) • ξ = v + h • ξ := by
    rw [add_assoc,← add_smul,add_halves]
  simp only [diff,inc,he]
  ring

theorem Modulus.derivative (hm : Modulus f α B) (hf : Control f M)
    (hc : ContDiff ℝ 1 f) (ha : 0 < α) (hB : 0 < B) (hh : Small h)
    (hξ : ‖ξ‖ ≤ 1) (v : Velocity) :
    ‖fderiv ℝ (diff ξ (h/2) f) v - fderiv ℝ (diff ξ h f) v‖ ≤
      (B+4*M)*h^(α/2) := by
  have hM := hf.pos
  have hp := hh.1.1
  rw [norm_sub_rev]
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro η hη
  rw [ContinuousLinearMap.sub_apply,Real.norm_eq_abs,derivative_double hc,
    abs_div,abs_of_pos hp,div_le_iff₀ hp]
  exact (hm.second hf ha hh ((displacement hξ (half_pos hp).le).trans
    (half_le_self hp.le)) hη.le v).trans_eq (by ring)

end Appendix.ClassicalUpgrade.Third
end FengWangKac.Boltzmann
