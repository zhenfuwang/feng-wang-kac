import FengWangKac.BoltzmannHSEahSupport

/-! # Spatial and Riesz contributions of nearby partners -/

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

variable {p q : Pair} {δ₀ R₀ C₀ C₁ κ₀ : ℝ}
open Fisher.LocalCap

theorem tiny_fee (hr : 0 < r) (hη : 0 < η) (hν : ν₀ ∈ Ioo (0:ℝ) (1/2))
    (hγ : γ = -2-2*ν₀) (hs : 0 ≤ s) (h : s ≤ η*r) :
    r^ν₀*(s^(γ+1)/r) ≤ η^(1-ν₀)*s^(-(2+ν₀)) := by
  rcases hs.eq_or_lt with hz|hz
  · rw [← hz,Real.zero_rpow (by linarith [hν.1] : γ+1 ≠ 0),zero_div,mul_zero]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg le_rfl _)
  rw [show γ+1 = 1-ν₀ + -(2+ν₀) by linarith,Real.rpow_add hz]
  have he := Real.rpow_le_rpow hs h (by linarith [hν.2] : 0 ≤ 1-ν₀)
  rw [Real.mul_rpow hη.le hr.le,Real.rpow_sub hr,Real.rpow_one] at he
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (show r^ν₀*s^(1-ν₀)/r ≤ η^(1-ν₀) from ?_)
    (show 0 ≤ s^(-(2+ν₀)) by positivity))
  · exact le_of_eq (by ring)
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he
    (by positivity : 0 ≤ r^ν₀)) hr.le).trans_eq ?_
  field_simp

theorem outer_fee (hr : 0 < r) (hη : 0 < η) (hν : 0 < ν₀)
    (hγ : γ = -2-2*ν₀) (h : η*r ≤ s) :
    r^ν₀*(s^(γ+1)/r) ≤ η^(γ+1)*r^(-(2+ν₀)) := by
  have ht := Real.rpow_le_rpow_of_nonpos (mul_pos hη hr) h
    (show γ+1 ≤ 0 by linarith)
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ht hr.le)
    (show 0 ≤ r^ν₀ by positivity)).trans_eq ?_
  rw [Real.mul_rpow hη.le hr.le,show -(2+ν₀) = ν₀ + (γ+1) - 1 by linarith,
    Real.rpow_sub hr,Real.rpow_add hr ν₀ (γ+1),Real.rpow_one]
  ring

theorem split_fee (hf : Slice f ν₀ X B P) (hr : 0 < r) (hη : 0 < η)
    (hγ : γ = -2-2*ν₀) (v w : Velocity) :
    r^ν₀ * (fee γ (v,w)/r) * f w ≤
      η^(1-ν₀)*weightedMass f v ν₀ w + η^(γ+1)*r^(-(2+ν₀))*f w := by
  have he := hf.basic.nonneg w
  change r^ν₀ * (‖v-w‖^(γ+1)/r) * f w ≤ _
  rw [norm_sub_rev]
  rcases le_total ‖w-v‖ (η*r) with h|h
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    exact (mul_le_mul_of_nonneg_right (tiny_fee hr hη
      ⟨hf.positive,hf.below⟩ hγ (norm_nonneg _) h) he).trans_eq (by unfold weightedMass; ring)
  exact le_add_of_nonneg_of_le (mul_nonneg (by positivity) (hf.weighted_nn _ _))
    (mul_le_mul_of_nonneg_right (outer_fee hr hη hf.positive hγ h) he)

def nearby (f : Velocity → ℝ) (γ ν₀ X B P L η r : ℝ) :=
  η^(1-ν₀)*(B*P) + η^(γ+1)*L^(2+ν₀)*envelope X (2+ν₀) (L*r) f

theorem nearby_nn (hf : Slice f ν₀ X B P) (hr : 0 < r) (hη : 0 < η) (hL : 1 ≤ L)
    (γ : ℝ) : 0 ≤ nearby f γ ν₀ X B P L η r := by
  have h₀ := hf.one
  have h₁ := hf.time
  have he := envelope_nn (zero_le_one.trans hf.high) hf.basic.integrable hf.basic.nonneg
    (2+ν₀) (by positivity : 0 < L*r)
  unfold nearby
  positivity

end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
