import FengWangKac.BoltzmannHSEajApprox

/-! # Endpoint scaling at the grazing switch -/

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

theorem wide_scale (hγ : γ = -2-2*ν₀) (hr : 0 < r) (hA : 0 < A) (hd : 0 < d) :
    r^ν₀*d^γ*(A*r/d)^(-ν₀) = A^(-ν₀)*d^(-(2+ν₀)) := by
  rw [Real.div_rpow (by positivity) hd.le,Real.mul_rpow hA.le hr.le,
    Real.rpow_neg hr.le,Real.rpow_neg hd.le,
    show -(2+ν₀) = γ+ν₀ by linarith,Real.rpow_add hd]
  field_simp

theorem brief_scale (hγ : γ = -2-2*ν₀) (hr : 0 < r) (hA : 1 ≤ A) (hd : 0 < d) :
    r^ν₀*d^γ*(A*r/d)^(1-ν₀) = A^(1-ν₀)*(r/d)*d^(-(2+ν₀)) := by
  have hA' := zero_lt_one.trans_le hA
  rw [sub_eq_add_neg,Real.rpow_add (by positivity : 0 < A*r/d),Real.rpow_one,
    Real.rpow_add hA',Real.rpow_one]
  calc
    _ = A*(r/d)*(r^ν₀*d^γ*(A*r/d)^(-ν₀)) := by ring
    _ = _ := by rw [wide_scale hγ hr hA' hd]; ring

def freezingCost (A G : ℝ) := 5120*(8*A)^3*11264*A*G*A

theorem freezing_nn (hA : 1 ≤ A) (hG : 1 ≤ G) :
    0 ≤ freezingCost A G := by unfold freezingCost; positivity

theorem comparison_price (hb : Charges b ν₀ G) (hf : Slice f ν₀ X B P)
    (hp : Probe r ψ) (hc : Cap f X r B Z) (hγ : γ = -2-2*ν₀)
    (hA : 1 ≤ A) (hL : 16*A ≤ L) (hs : 16*A*r ≤ √r) (hd : L*r ≤ ‖x-w‖) :
    r^ν₀*(partialRate (minor b (A*r/‖x-w‖)) γ X ψ f x w -
      fixedRate b γ (A*r/‖x-w‖) X ψ f x w) ≤
      freezingCost A G/L * Z * ‖x-w‖^(-(2+ν₀)) := by
  have hr := hp.radius
  have hG := hb.size
  have hZ := hc.positive
  have hl : 0 < L := by linarith
  have hd' := (mul_pos hl hr).trans_le hd
  have h₁ := rate_compare hb hf hp hγ hA ((mul_le_mul_of_nonneg_right hL hr.le).trans hd)
  have h₂ := hc.remote hf (by linarith : 1 ≤ 8*A) (by linarith) x
  refine (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ r^ν₀)).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ 11264*A*‖x-w‖^γ))
    (by positivity : 0 ≤ G*(A*r/‖x-w‖)^(1-ν₀))) (by positivity : 0 ≤ r^ν₀)).trans ?_
  have ha := (Real.rpow_le_rpow_of_exponent_le hA
    (by linarith [hf.positive] : 1-ν₀ ≤ 1)).trans_eq (Real.rpow_one _)
  have hu : r/‖x-w‖ ≤ 1/L := by
    rw [div_le_div_iff₀ hd' hl]
    linarith
  let q := 5120*(8*A)^3*Z*11264*A*G
  have hq : 0 ≤ q := by unfold q; positivity
  calc
    _ = q * (r^ν₀*‖x-w‖^γ*(A*r/‖x-w‖)^(1-ν₀)) := by unfold q; ring
    _ ≤ q * (A * (1/L) * ‖x-w‖^(-(2+ν₀))) := by
      rw [brief_scale hγ hr hA hd']
      gcongr
    _ = _ := by unfold q freezingCost; ring

end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
