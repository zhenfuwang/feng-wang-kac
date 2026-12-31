import FengWangKac.BoltzmannHSEckFreeze
import FengWangKac.BoltzmannHSEckDefs

/-! # Quantitative error after freezing, for every very soft exponent -/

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

variable {p q : Pair} {δ₀ R₀ C₀ C₁ κ : ℝ}
open Fisher.LocalCap
namespace Frozen
def variationCost (B G A L ν₀ : ℝ) := 10000000*B*G*(A^5/L + A^(-ν₀))

theorem far_scales (hν : 0 < ν₀) (hB : 1 ≤ B) (hG : 1 ≤ G) (hZ : 0 ≤ Z)
    (hr : 0 < r) (hA : 1 ≤ A) (hL : 16*A ≤ L) (hd : L*r ≤ d) (γ : ℝ) :
    r^ν₀ * (B*(8*A)^3*Z * (11264*A*d^γ) * (G*(A*r/d)^(1-ν₀)) +
      128*d^γ * (B*16^3*Z) * (G*(A*r/d)^(-ν₀))) ≤
      variationCost B G A L ν₀ * Z * d^(γ+ν₀) := by
  have ha := zero_lt_one.trans_le hA
  have hl : 0 < L := by linarith
  have hd' := (mul_pos hl hr).trans_le hd
  have hw : r^ν₀*d^γ*(A*r/d)^(-ν₀) = A^(-ν₀)*d^(γ+ν₀) := by
    rw [Real.div_rpow (by positivity) hd'.le,Real.mul_rpow ha.le hr.le,
      Real.rpow_neg hr.le,Real.rpow_neg hd'.le,Real.rpow_add hd']
    field_simp
  have he : r^ν₀*d^γ*(A*r/d)^(1-ν₀) ≤ A*(1/L)*d^(γ+ν₀) := by
    have hu : r/d ≤ 1/L := by rw [div_le_div_iff₀ hd' hl]; linarith
    rw [sub_eq_add_neg,Real.rpow_add (by positivity : 0 < A*r/d),Real.rpow_one]
    calc
      _ = A*(r/d)*(r^ν₀*d^γ*(A*r/d)^(-ν₀)) := by ring
      _ ≤ _ := by
        rw [hw,← mul_assoc (A*(r/d))]
        have h := Real.rpow_le_one_of_one_le_of_nonpos hA (neg_nonpos.mpr hν.le)
        exact mul_le_mul_of_nonneg_right
          ((mul_le_of_le_one_right (by positivity) h).trans
            (mul_le_mul_of_nonneg_left hu ha.le)) (by positivity)
  let D := 10000000*B*G*Z
  have hD : 0 ≤ D := by unfold D; positivity
  calc
    _ = (8^3*11264*B*G*Z)*A^4 * (r^ν₀*d^γ*(A*r/d)^(1-ν₀)) +
        (128*16^3*B*G*Z) * (r^ν₀*d^γ*(A*r/d)^(-ν₀)) := by ring
    _ ≤ D*A^4*(A*(1/L)*d^(γ+ν₀)) + D*(A^(-ν₀)*d^(γ+ν₀)) := by
      rw [hw]
      unfold D
      gcongr <;> norm_num
    _ = _ := by unfold D variationCost; ring

def unrestricted (b : Angular) (γ : ℝ) (ψ f : Velocity → ℝ) (x w : Velocity) :=
  ∫ v, f v * effect b γ ψ x (v,w)

theorem error (hb : Charges b ν₀ G) (hf : Density f) (hp : Probe r ψ)
    (hν : 0 < ν₀) (hγ : VerySoft γ) (hB : 1 ≤ B) (hZ : 0 ≤ Z)
    (hc : ∀ y, ∀ a ≥ (1:ℝ), (∫ v in closedBall y (a*r), f v) ≤ B*a^3*Z)
    (hA : 2 ≤ A) (hL : 16*A ≤ L) (hd : L*r ≤ ‖x-w‖) :
    r^ν₀ * (unrestricted b γ ψ f x w - grazing b γ (A*r/‖x-w‖) ψ f x w) ≤
      variationCost B G A L ν₀ * Z * ‖x-w‖^(γ+ν₀) := by
  have ha : 1 ≤ A := by linarith
  have hr := hp.radius
  have h₀ : 16*A*r ≤ ‖x-w‖ := (mul_le_mul_of_nonneg_right hL hr.le).trans hd
  have h₁ : 32*r ≤ ‖x-w‖ := by nlinarith
  have h₂ : γ ∈ Icc (-3:ℝ) 0 := ⟨hγ.1.le,by linarith [hγ.2]⟩
  have hd' : 0 < ‖x-w‖ := by linarith
  have hs : 0 < A*r/‖x-w‖ := by positivity
  have he := freeze hb hf hp h₂ ha h₀ (hc x (8*A) (by linarith))
  have hh := wide_rate hb hf hp h₁ h₂ (fun y => hc y 16 (by norm_num)) hs
  have hi := from_abs (hf.measurable.mul
    (((major_part b _).measurable hp γ x).comp (measurable_id.prodMk measurable_const)))
    hh.integrable
  have hj := (le_abs_self _).trans (abs_integral_le_integral_abs.trans hh.le)
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    (far_scales hν hB hb.size hZ hr ha hL hd γ)
  unfold unrestricted
  simp_rw [fun p => split_effect hb hp γ (A*r/‖x-w‖) x p,mul_add]
  simp only [Function.comp_def,id_eq] at hi
  rw [integral_add he.1 hi,add_sub_right_comm]
  exact add_le_add he.2 hj

end Frozen
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
