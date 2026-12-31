import FengWangKac.BoltzmannHSEcsReserve

/-! # A damped reserve for a relative shift bound -/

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
namespace Kato
namespace InteriorTrace
open Frozen

variable {F₀ : Velocity → ℝ} {Q N₀ B₀ R₀' H₀ θ₀ ξ₀ ν V E E₀ F₁ G₀ U₀ : ℝ}
theorem grazing_price (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Charges b ν₀ G)
    (hγ : VerySoft γ) (hf : Density f) (hp : Probe r ψ)
    (hx : ShiftBound ψ f x r Q H) (hH : 0 ≤ H) (hQ : A ≤ Q) (hZ : Z = sample ψ f x) (hZ' : 0 ≤ Z)
    (hX : X = 1+‖x‖) (hκ : 0 < κ) (hw : ‖w‖ ≤ 10 → κ ≤ f w)
    (hd : 0 < ‖x-w‖) (hK : 1 ≤ K) (hA : 16*X*K ≤ A) (ht : 2*(K*r) ≤ 1) :
    f w * grazing b γ (A*r/‖x-w‖) ψ f x w ≤
      f w * ‖x-w‖^γ * (H/(Q*r)*‖x-w‖) * (G*(A*r/‖x-w‖)^(1-ν₀)) +
      (κ/(8*X)^3)*(beam b (K*r) X (aim r f x) x w - Frozen.loss l ν₀ K r Z x w) := by
  have hX' : 1 ≤ X := by rw [hX]; exact le_add_of_nonneg_right (norm_nonneg _)
  have hr := hp.radius
  have hs : 0 < K*r := by positivity
  have hD : 0 ≤ κ/(8*X)^3 := by positivity

  have ha := (zero_lt_one.trans_le
    (one_le_mul_of_one_le_of_one_le hX' hK))
  have hA' : 0 < A := by linarith
  have hi (D : ℝ) := reserved (γ := γ) (D := D) hg hf hp hx hH (hA'.trans_le hQ) hs
    (show 0 < A*r/‖x-w‖ by positivity) (show ‖x-w‖*(A*r/‖x-w‖) ≤ Q*r by
      rw [mul_div_cancel₀ _ hd.ne']; exact mul_le_mul_of_nonneg_right hQ hr.le)
  by_cases hh : w ∈ background x
  · have h₀ := background_geometry hh
    have h₁ : 2*(K*r) ≤ A*r/‖x-w‖ := by
      rw [le_div_iff₀ (zero_lt_one.trans_le h₀.2.1)]
      have h₂ : ‖x-w‖ ≤ 8*X := by rw [hX]; exact h₀.2.2
      linarith only [mul_le_mul_of_nonneg_left h₂ hs.le,mul_le_mul_of_nonneg_right hA hr.le]
    exact (hi _ hD (background_weight hh hX hκ hγ hw) (Or.inr h₁)).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (release hb hg hf hp hZ hZ' hh hX hs ht) hD))
  rw [Frozen.loss,indicator_of_notMem hh,sub_zero]
  refine (hi 0 le_rfl (mul_nonneg (hf.nonneg w) (by positivity)) (Or.inl rfl)).trans ?_
  rw [zero_mul,add_zero]
  exact le_add_of_nonneg_right
    (mul_nonneg hD (beam_nn (fun _ => (aim_mem hf _ _ _).1) _ _ _ _ _))

theorem shift_scale (hr : 0 < r) (hd : 0 < d) (hA : 1 ≤ A) (hQ : 0 < Q)
    (hν : 0 < ν₀) (hF : 0 ≤ F) (hH : 0 ≤ H) (hG : 0 ≤ G) (γ : ℝ) :
    r^ν₀ * (F * d^γ * (H/(Q*r)*d) * (G*(A*r/d)^(1-ν₀))) ≤
      H*G*(A/Q)*(d^(γ+ν₀)*F) := by
  have ha := zero_lt_one.trans_le hA
  have he : r^ν₀*d^γ*d*(A*r/d)^(1-ν₀) =
      A^(-ν₀)*A*r*d^(γ+ν₀) := by
    rw [sub_eq_add_neg,Real.rpow_add (by positivity : 0 < A*r/d),Real.rpow_one,
      Real.div_rpow (by positivity) hd.le,Real.mul_rpow ha.le hr.le,
      Real.rpow_neg hr.le,Real.rpow_neg hd.le,Real.rpow_add hd]
    field_simp
  refine le_trans (le_of_eq ?_) (mul_le_of_le_one_left
    (show 0 ≤ H*G*(A/Q)*(d^(γ+ν₀)*F) by positivity)
    (Real.rpow_le_one_of_one_le_of_nonpos hA (neg_nonpos.mpr hν.le)))
  calc
    _ = F*H*G/(Q*r)*(r^ν₀*d^γ*d*(A*r/d)^(1-ν₀)) := by ring
    _ = _ := by rw [he]; field_simp

end InteriorTrace
end Kato
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
