import FengWangKac.BoltzmannHSEakReserve

/-! # Angular control after removing the dissipative component -/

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

theorem top_step (hf : Slice f ν₀ X B P) (hp : Probe r ψ) (hc : Cap f X r B Z)
    (hx : Top X ψ f x) (hA : 4 ≤ A) (hu : A*r ≤ √r) (hd : 0 < ‖x-w‖)
    (hs : bend (incoming (x,w)) σ ≤ A*r/‖x-w‖) :
    step X ψ f x w σ ≤ (287000*‖x-w‖/√r*Z) * bend (incoming (x,w)) σ := by
  have hr := hp.radius
  have hh := (le_div_iff₀' hd).mp hs
  have he : ‖shift (x,w) σ‖ ≤ ‖x-w‖/2 * bend (incoming (x,w)) σ := bend_shift _ _
  have h₁ : ‖shift (x,w) σ‖ ≤ ‖x-w‖ * bend (incoming (x,w)) σ :=
    he.trans (mul_le_mul_of_nonneg_right (half_le_self hd.le) (bend_nn _ _))
  have h₂ := hc.transport hf hp hx
    ((mul_le_mul_of_nonneg_right hA hr.le).trans hu) (h₁.trans (hh.trans hu))
  exact h₂.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h₁ (Real.sqrt_nonneg r))
      (by norm_num : (0:ℝ) ≤ 287000)) hc.positive).trans_eq (by ring))

theorem reserve_weight (hf : Density f)
    (h₀ : κ₀*bump ‖x-w‖ ≤ f w * ‖x-w‖^γ)
    (hr : 0 < r) (hK : 1 ≤ K) (hA : 4*K ≤ A) (b : Angular) (σ : Direction) :
    κ₀*bump ‖x-w‖ * ribbon b (incoming (x,w)) (K*r) σ ≤
      f w * ‖x-w‖^γ * brief b (incoming (x,w)) (A*r/‖x-w‖) σ := by
  by_cases hz : bump ‖x-w‖ = 0
  · rw [hz,mul_zero,zero_mul]
    exact mul_nonneg (mul_nonneg (hf.nonneg _) (by positivity)) (brief_nn _ _ _ _)
  have hd := bump_pos hz
  have hs : 2*(K*r) ≤ A*r/‖x-w‖ := by
    rw [le_div_iff₀ (zero_lt_one.trans hd.1)]
    linarith [mul_le_mul_of_nonneg_right hA hr.le,
      mul_le_mul_of_nonneg_left hd.2.le (show 0 ≤ K*r by positivity)]
  exact mul_le_mul h₀ (ribbon_brief hs _ _ _) (ribbon_nn _ _ _ _)
    (mul_nonneg (hf.nonneg _) (by positivity))

theorem reserve_point (hf : Slice f ν₀ X B P) (hp : Probe r ψ) (hc : Cap f X r B Z)
    (hx : Top X ψ f x) (hK : 1 ≤ K) (hA : 4*K ≤ A) (hu : A*r ≤ √r) (hd : 0 < ‖x-w‖)
    (hκ : 0 ≤ κ₀) (h₀ : κ₀*bump ‖x-w‖ ≤ f w * ‖x-w‖^γ)
    (b : Angular) (σ : Direction) :
    f w * ‖x-w‖^γ *
      (brief b (incoming (x,w)) (A*r/‖x-w‖) σ * step X ψ f x w σ) -
      κ₀*bump ‖x-w‖ * (ribbon b (incoming (x,w)) (K*r) σ * step X ψ f x w σ) ≤
      f w * ‖x-w‖^γ * (287000*‖x-w‖/√r*Z) *
      (brief b (incoming (x,w)) (A*r/‖x-w‖) σ * bend (incoming (x,w)) σ) := by
  have he := reserve_weight hf.basic h₀ hp.radius hK hA b σ
  have hh := mul_nonneg (mul_nonneg hκ (bump_mem ‖x-w‖).1)
    (ribbon_nn b (incoming (x,w)) (K*r) σ)
  by_cases hz : brief b (incoming (x,w)) (A*r/‖x-w‖) σ = 0
  · rw [hz,mul_zero] at he
    rw [hz,← mul_assoc (κ₀*bump _),he.antisymm hh,zero_mul,zero_mul,mul_zero,mul_zero,sub_zero]
  have hz' := top_step hf hp hc hx (by linarith) hu hd (brief_of_ne hz).1
  have hi := mul_le_mul_of_nonneg_left hz' (sub_nonneg.mpr he)
  have hj := mul_nonneg hh (show 0 ≤ 287000*‖x-w‖/√r*Z*bend (incoming (x,w)) σ from
    mul_nonneg (mul_nonneg (by positivity) hc.positive) (bend_nn _ _))
  linarith only [hi,hj]

end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
