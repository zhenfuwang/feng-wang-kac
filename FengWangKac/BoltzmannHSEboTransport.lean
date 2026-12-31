import FengWangKac.BoltzmannHSEboStock

/-! # Lipschitz cost of moving the taper at a compact maximum -/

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
theorem Raw.transport (hc : Raw f X r Z) (hf : Density f) (hp : Probe r ψ)
    (hx : Top X ψ f x) (hz : ‖z‖ ≤ 1) :
    gate X x * (sample ψ f (x-z) - sample ψ f x) ≤ 56*‖z‖*Z := by
  rw [mul_sub]
  refine (sub_le_sub_left (hx.maximal (x-z)) _).trans ?_
  rw [tapered,← sub_mul]
  have he := gate_gap zero_lt_one (x := x) (y := x-z) (by rwa [sub_sub_cancel]) X
  rw [sub_sub_cancel,div_one,shield,max_eq_right (loc_mem X (x-z)).2,one_pow,mul_one] at he
  have hy : ‖x-z‖ ≤ X+1 := (norm_sub_le _ _).trans (add_le_add hx.inside hz)
  refine (le_abs_self _).trans ((abs_mul _ _).trans_le ?_)
  exact (mul_le_mul he ((hp.le hf _).trans (hc _ hy)) (abs_nonneg _)
    (by positivity)).trans_eq (by ring)

theorem top_step (hf : Slice f ν₀ X B P) (hp : Probe r ψ) (hc : Raw f X r Z)
    (hZ : 0 ≤ Z) (hx : Top X ψ f x) (hu : A*r ≤ 1) (hd : 0 < ‖x-w‖)
    (hs : bend (incoming (x,w)) σ ≤ A*r/‖x-w‖) :
    step X ψ f x w σ ≤ (56*‖x-w‖*Z) * bend (incoming (x,w)) σ := by
  have hh := (le_div_iff₀' hd).mp hs
  have he : ‖shift (x,w) σ‖ ≤ ‖x-w‖/2 * bend (incoming (x,w)) σ := bend_shift _ _
  have h₁ : ‖shift (x,w) σ‖ ≤ ‖x-w‖ * bend (incoming (x,w)) σ :=
    he.trans (mul_le_mul_of_nonneg_right (half_le_self hd.le) (bend_nn _ _))
  exact (hc.transport hf.basic hp hx (h₁.trans (hh.trans hu))).trans
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁
      (by norm_num : (0:ℝ) ≤ 56)) hZ).trans_eq (by ring))

theorem reserve_point (hf : Slice f ν₀ X B P) (hp : Probe r ψ) (hc : Raw f X r Z) (hZ : 0 ≤ Z)
    (hx : Top X ψ f x) (hK : 1 ≤ K) (hA : 4*K ≤ A) (hu : A*r ≤ 1) (hd : 0 < ‖x-w‖)
    (hκ : 0 ≤ κ₀) (h₀ : κ₀*bump ‖x-w‖ ≤ f w * ‖x-w‖^γ)
    (b : Angular) (σ : Direction) :
    f w * ‖x-w‖^γ *
      (brief b (incoming (x,w)) (A*r/‖x-w‖) σ * step X ψ f x w σ) -
      κ₀*bump ‖x-w‖ * (ribbon b (incoming (x,w)) (K*r) σ * step X ψ f x w σ) ≤
      f w * ‖x-w‖^γ * (56*‖x-w‖*Z) *
      (brief b (incoming (x,w)) (A*r/‖x-w‖) σ * bend (incoming (x,w)) σ) := by
  have he := reserve_weight hf.basic h₀ hp.radius hK hA b σ
  have hh := mul_nonneg (mul_nonneg hκ (bump_mem ‖x-w‖).1)
    (ribbon_nn b (incoming (x,w)) (K*r) σ)
  by_cases hz : brief b (incoming (x,w)) (A*r/‖x-w‖) σ = 0
  · rw [hz,mul_zero] at he
    rw [hz,← mul_assoc (κ₀*bump _),he.antisymm hh,zero_mul,zero_mul,mul_zero,mul_zero,sub_zero]
  have hz' := top_step hf hp hc hZ hx hu hd (brief_of_ne hz).1
  have hi := mul_le_mul_of_nonneg_left hz' (sub_nonneg.mpr he)
  have hj := mul_nonneg hh (show 0 ≤ 56*‖x-w‖*Z*bend (incoming (x,w)) σ from
    mul_nonneg (mul_nonneg (by positivity) hZ) (bend_nn _ _))
  linarith only [hi,hj]

end Bootstrap
end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
