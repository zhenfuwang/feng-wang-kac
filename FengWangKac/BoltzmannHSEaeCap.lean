import FengWangKac.BoltzmannHSEaeGate

/-! # Covering and transporting tapered mass probes -/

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

namespace Cap

variable (hc : Cap f X r B Z) (hf : Slice f ν₀ X B P)
include hc hf

theorem remote (hL : 1 ≤ L) (h : 2*L*r ≤ √r) (x : Velocity) :
    gate X x * (∫ v in closedBall x (L*r), f v) ≤ 5120*L^3*Z := by
  rw [show 5120*L^3*Z = 128*L^3*(8*(Z+4*Z)) by ring]
  refine cover hf.basic hc.radius hL (gate_nn _ _) fun y hy => ?_
  rw [mem_closedBall,dist_comm,dist_eq_norm] at hy
  have h₁ := mul_le_mul_of_nonneg_right (gate_small (hy.trans h) X)
    (sample_nn hf.basic hc.radius y)
  refine h₁.trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (mul_le_mul_of_nonneg_right (shield_bound (Real.sqrt_nonneg _) X y)
    (sample_nn hf.basic hc.radius y)).trans ?_
  rw [add_mul]
  refine add_le_add (hc.ceiling y) ?_
  exact (mul_le_mul_of_nonneg_left (hf.sample_upper hc.radius y) (by positivity)).trans
    (le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hc.reserve (by norm_num)))

theorem shield_mass (h : 4*r ≤ √r) (x : Velocity) :
    shield X (√r) x * (∫ v in closedBall x (2*r), f v) ≤ 41000*Z := by
  have h₀ := setIntegral_nonneg (μ := volume) measurableSet_closedBall
    (fun v (_ : v ∈ closedBall x (2*r)) => hf.basic.nonneg v)
  refine (mul_le_mul_of_nonneg_right (shield_bound (Real.sqrt_nonneg _) X x) h₀).trans ?_
  rw [add_mul]
  have hm := hc.remote hf (by norm_num : (1:ℝ) ≤ 2) (by linarith) x
  have hb := mul_le_mul_of_nonneg_left
    (hf.ball x (2*r) (by have := hc.radius; positivity)) (pow_nonneg (Real.sqrt_nonneg r) 3)
  linarith only [hm,hb,hc.reserve,hc.positive]

theorem shield_probe (hp : Probe r ψ) (h : 4*r ≤ √r) (x : Velocity) :
    shield X (√r) x * |sample ψ f x| ≤ 41000*Z :=
  (mul_le_mul_of_nonneg_left (hp.le hf.basic x) (shield_nn _ _ _)).trans
    (hc.shield_mass hf h x)

theorem gate_probe (hp : Probe r ψ) (h : 4*r ≤ √r) (hs : ‖x-y‖ ≤ √r) :
    |gate X x * sample ψ f y - tapered X ψ f y| ≤ 287000*(‖x-y‖/√r)*Z := by
  have hr := hc.radius
  rw [tapered,← sub_mul,abs_mul]
  refine (mul_le_mul_of_nonneg_right (gate_gap (by positivity) hs X) (abs_nonneg _)).trans ?_
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (hc.shield_probe hf hp h y)
    (by positivity : 0 ≤ 7*(‖x-y‖/√r))).trans_eq (by ring)

theorem transport (hp : Probe r ψ) (hx : Top X ψ f x) (h : 4*r ≤ √r) (hs : ‖z‖ ≤ √r) :
    gate X x * (sample ψ f (x-z) - sample ψ f x) ≤ 287000*(‖z‖/√r)*Z := by
  rw [mul_sub]
  have h₁ := hc.gate_probe hf hp h (x := x) (y := x-z) (by rwa [sub_sub_cancel])
  rw [sub_sub_cancel] at h₁
  exact (sub_le_sub_left (hx.maximal (x-z)) _).trans ((le_abs_self _).trans h₁)

end Cap

end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
