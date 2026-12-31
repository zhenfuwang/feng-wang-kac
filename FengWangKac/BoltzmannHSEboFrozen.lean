import FengWangKac.BoltzmannHSEboTransport

/-! # A full linear gain in the frozen angular transport error -/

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

variable {F₀ : Velocity → ℝ} {U : Frame}

open scoped NNReal
variable {Q Y₀ V₀ R₁ N₀ : ℝ → ℝ} {k₀ : ℝ≥0} {α₀ ρ₁ δ₁ ε₁ η₀ a₁ b₀ b₁ : ℝ}


namespace Interior


namespace Bootstrap
theorem frozen_contact (hb : Charges b ν₀ G) (hf : Slice f ν₀ X B P)
    (hp : Probe r ψ) (hc : Raw f X r Z) (hZ : 0 ≤ Z) (hx : Top X ψ f x)
    (hK : 1 ≤ K) (hA : 4*K ≤ A) (hu : A*r ≤ 1) (hd : 0 < ‖x-w‖)
    (hκ : 0 ≤ κ₀) (h₀ : κ₀*bump ‖x-w‖ ≤ f w * ‖x-w‖^γ) :
    f w * fixedRate b γ (A*r/‖x-w‖) X ψ f x w - κ₀ * reserve b (K*r) X ψ f x w ≤
      f w * ‖x-w‖^γ * (56*‖x-w‖*Z) * (G*(A*r/‖x-w‖)^(1-ν₀)) := by
  have hr := hp.radius
  have ha : 0 < A := by linarith
  have hs : 0 < A*r/‖x-w‖ := by positivity
  have he := (hb.short (incoming (x,w)) hs).scale
    (show 0 ≤ f w * ‖x-w‖^γ * (56*‖x-w‖*Z) from
      mul_nonneg (mul_nonneg (hf.basic.nonneg _) (by positivity))
        (mul_nonneg (by positivity) hZ))
  rw [fixed_formula hb hp hf.basic γ X x w hs,reserve,← mul_assoc,← mul_assoc κ₀,
    ← integral_const_mul,← integral_const_mul]
  have hi := (step_short hb hp hf.basic X x w hs).const_mul (f w * ‖x-w‖^γ)
  have hj := (step_ribbon hb hp hf.basic X x w (show 0 < K*r by positivity)).const_mul
    (κ₀*bump ‖x-w‖)
  rw [← integral_sub hi hj]
  exact (integral_mono (hi.sub hj) he.integrable
    (reserve_point hf hp hc hZ hx hK hA hu hd hκ h₀ b)).trans he.le

def taper (A G : ℝ) := 56*A*G

theorem taper_nn (hA : 1 ≤ A) (hG : 1 ≤ G) : 0 ≤ taper A G := by
  unfold taper
  positivity

theorem frozen_price (hb : Charges b ν₀ G) (hf : Slice f ν₀ X B P)
    (hp : Probe r ψ) (hc : Raw f X r Z) (hZ : 0 ≤ Z) (hx : Top X ψ f x) (hγ : γ = -2-2*ν₀)
    (hK : 1 ≤ K) (hA : 4*K ≤ A) (hu : A*r ≤ 1) (hd : 0 < ‖x-w‖)
    (hκ : 0 ≤ κ₀) (h₀ : κ₀*bump ‖x-w‖ ≤ f w * ‖x-w‖^γ) :
    r^ν₀ * (f w * fixedRate b γ (A*r/‖x-w‖) X ψ f x w - κ₀ * reserve b (K*r) X ψ f x w) ≤
      taper A G * r * Z * weightedMass f x ν₀ w := by
  have hr := hp.radius
  have h₁ : 1 ≤ A := by linarith
  have hG := hb.size
  have hf₀ := hf.basic.nonneg w

  have ha := (Real.rpow_le_rpow_of_exponent_le h₁
    (by linarith [hf.positive] : 1-ν₀ ≤ 1)).trans_eq (Real.rpow_one _)
  refine (mul_le_mul_of_nonneg_left (frozen_contact hb hf hp hc hZ hx hK hA hu hd hκ h₀)
    (show 0 ≤ r^ν₀ by positivity)).trans ?_
  rw [weightedMass,norm_sub_rev w x,taper]
  let Y := f w * (56*‖x-w‖*Z) * G
  have hY : 0 ≤ Y := by unfold Y; positivity
  calc
    _ = Y * (r^ν₀*‖x-w‖^γ*(A*r/‖x-w‖)^(1-ν₀)) := by unfold Y; ring
    _ ≤ Y * (A*(r/‖x-w‖)*‖x-w‖^(-(2+ν₀))) := by
      rw [brief_scale hγ hr h₁ hd]
      gcongr
    _ = _ := by
      unfold Y
      field_simp

end Bootstrap
end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
