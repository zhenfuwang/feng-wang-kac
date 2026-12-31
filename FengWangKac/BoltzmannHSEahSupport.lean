import FengWangKac.BoltzmannHSEagReversal

/-! # Localization of incoming velocities under the folded collision rule -/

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

theorem folded_shift (h : 0 ≤ dot (incoming p) σ) :
    4*‖shift p σ‖ ≤ 3*speed p := by
  have hs := speed_nonneg p
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,shift_square]
  linarith [mul_nonneg (sq_nonneg (speed p)) h,sq_nonneg (speed p)]

theorem folded_geometry (ha : 0 ≤ dot (incoming (v,w)) σ)
    (hg : ‖(outgoing (v,w) σ).1-x‖ ≤ 2*r) :
    speed (v,w) ≤ 4*‖x-w‖ + 8*r ∧ ‖v-x‖ ≤ 3*‖x-w‖ + 8*r ∧
      ‖x-w‖ ≤ 2*speed (v,w)+2*r := by
  have h₁ := norm_sub_le_norm_sub_add_norm_sub v (v + shift (v,w) σ) x
  rw [show v - (v + shift (v,w) σ) = -shift (v,w) σ by abel, norm_neg] at h₁
  rw [outgoing_shift] at hg
  change ‖v + shift (v,w) σ - x‖ ≤ _ at hg
  have h₂ : speed (v,w) ≤ ‖v-x‖+‖x-w‖ := norm_sub_le_norm_sub_add_norm_sub v x w
  have h₃ : ‖x-w‖ ≤ ‖v-x‖+speed (v,w) := by
    rw [norm_sub_rev v x]
    exact norm_sub_le_norm_sub_add_norm_sub x v w
  have h₄ := folded_shift ha
  constructor
  · linarith
  constructor <;> linarith [speed_nonneg (v,w)]

theorem far_speed (hr : 0 < r) (hd : 8*r ≤ ‖x-w‖)
    (ha : 0 ≤ dot (incoming (v,w)) σ) (hg : ‖(outgoing (v,w) σ).1-x‖ ≤ 2*r) :
    speed (v,w) ∈ Icc (‖x-w‖/4) (5*‖x-w‖) := by
  obtain ⟨h₁,h₂,h₃⟩ := folded_geometry ha hg
  constructor <;> linarith

theorem near_zero (hb : b.Folded) (hp : Probe r ψ) (hL : 1 ≤ L) (γ : ℝ)
    (hw : w ∈ closedBall x (L*r)) (hv : v ∉ closedBall x (16*L*r)) :
    effect b γ ψ x (v,w) = 0 := by
  rw [mem_closedBall,dist_eq_norm] at hv
  rw [mem_closedBall,dist_comm,dist_eq_norm] at hw
  have hr := le_mul_of_one_le_left hp.radius.le hL
  have hl : ψ (v-x) = 0 := hp.zero _ (by linarith [hp.radius])
  have hz (σ : Direction) : action b γ ψ x (v,w) σ = 0 := by
    by_cases hσ : b (dot (incoming (v,w)) σ) = 0
    · rw [action,hσ,zero_mul]
    have hg : 2*r ≤ ‖(outgoing (v,w) σ).1-x‖ := by
      by_contra! he
      have hh := (folded_geometry (hb _ hσ).1 he.le).2.1
      linarith [hp.radius]
    unfold action swing move gain
    simp only [hp.zero _ hg,hl,sub_self,mul_zero]
  simp [effect,hz]

theorem tested_support (hb : b.Folded) (hp : Probe r ψ) (hL : 1 ≤ L) (γ : ℝ)
    (hw : w ∈ closedBall x (L*r)) (hv : v ∉ closedBall x (16*L*r)) :
    tested b γ ψ f x (v,w) = 0 := by
  rw [tested,near_zero hb hp hL γ hw hv,mul_zero]

end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
