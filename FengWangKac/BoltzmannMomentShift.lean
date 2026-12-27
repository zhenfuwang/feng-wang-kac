import FengWangKac.BoltzmannMomentDifference

/-! # Two powers of relative speed in a conservative velocity-moment change -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : ℝ → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν : Measure Velocity} {ρ : ℝ} {I : Finset (Fin n)}
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m d₀ ρ₀ : ℝ} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}
variable {H : Velocity → ℝ} {x₁ y₁ : ℝ}
variable {α ν₀ β₀ μ₀ θ₀ a₀ b₀ : ℝ} {β : ℝ → ℝ}
variable {h : Velocity → ℝ} {p' : Pair}
open Sums
open Sharp.Rosenthal
variable {Z Y : Configuration n → ℝ} {B₀ : ℝ} {J : Pair → ℝ}
variable {ζ : Fin n → Fin n → Configuration n → ℝ}
variable {rate source : ℝ → ℝ}
variable {Φ Ψ : Configuration n → ℝ} {U₀ D₀ M₀ R₀ K₁ K₂ : ℝ}
variable {χ ψ₀ : Pair → ℝ} {e₀ : ℝ} {ζ₀ : Direction → ℝ}

theorem moment_pair_direction (hγ : VerySoft γ) (he : pairSize p' = pairSize p) :
    pairSum (softMoment γ) p - pairSum (softMoment γ) p' ≤
      16 * pairSize p ^ softOrder γ * speed p * ‖p.1 - p'.1‖ := by
  let r := softOrder γ
  let R := pairSize p
  let X := linearEnergy p.1
  let Y := linearEnergy p.2
  let X' := linearEnergy p'.1
  let Y' := linearEnergy p'.2
  have hR : 0 < R := pairSize_pos p
  have hr : r ∈ Icc (0:ℝ) 1 := hγ.order
  have hx : 0 < X := linearEnergy_pos _
  have hy : 0 < Y := linearEnergy_pos _
  have hx' : 0 < X' := linearEnergy_pos _
  have hy' : 0 < Y' := linearEnergy_pos _
  have hxR : X ≤ R := pairSize_left _
  have hyR : Y ≤ R := pairSize_right _
  have he' : Y-Y' = -(X-X') := by
    unfold X Y X' Y' linearEnergy
    unfold pairSize energy at he
    linarith only [he]
  have h₁ := lower_power_tangent hx hx' hr.1
  have h₂ := lower_power_tangent hy hy' hr.1
  rw [he'] at h₂
  have hu : pairSum (softMoment γ) p - pairSum (softMoment γ) p' ≤
      (1+r)*((X^r - Y^r)*(X-X')) := by
    change X^(1+r)+Y^(1+r)-(X'^(1+r)+Y'^(1+r)) ≤ _
    linarith only [h₁,h₂]
  have hc : R ≤ X+Y := by unfold R X Y pairSize linearEnergy energy; linarith
  have hd : |X^r-Y^r| * R ≤ 2*R^r*(2*√R*speed p) :=
    (energy_power_chord hx hy hr hxR hyR hc).trans
      (mul_le_mul_of_nonneg_left (linearEnergy_gap hxR hyR) (by positivity))
  have hf : |X-X'| ≤ 2*√R*‖p.1-p'.1‖ :=
    linearEnergy_gap hxR ((pairSize_left p').trans he.le)
  refine hu.trans ((le_abs_self _).trans ?_)
  rw [abs_mul,abs_of_nonneg (add_nonneg zero_le_one hr.1),abs_mul]
  have hq : 1+r ≤ 2 := by linarith only [hr.2]
  refine (mul_le_mul_of_nonneg_right hq (by positivity)).trans ?_
  apply (mul_le_mul_iff_left₀ hR).mp
  have hg := mul_le_mul hd hf (abs_nonneg _) (by have := speed_nonneg p; positivity)
  have hv : √R * √R = R := Real.mul_self_sqrt hR.le
  change _ ≤ 16 * R^r * speed p * ‖p.1 - p'.1‖ * R
  linarith only [hg,congrArg (fun z => R^r * speed p * ‖p.1 - p'.1‖ * z) hv]

def momentJump (γ : ℝ) (p : Pair) (σ : Direction) :=
  pairSum (softMoment γ) (outgoing p σ) - pairSum (softMoment γ) p

theorem momentJump_le (hγ : VerySoft γ) (p : Pair) (σ : Direction) :
    |momentJump γ p σ| ≤ 16 * pairSize p ^ softOrder γ * speed p * ‖shift p σ‖ := by
  have h₁ := moment_pair_direction hγ (pairSize_outgoing p σ)
  have h₂ := moment_pair_direction hγ (pairSize_outgoing p σ).symm
  rw [pairSize_outgoing,speed_outgoing] at h₂
  have he : ‖(outgoing p σ).1 - p.1‖ = ‖shift p σ‖ := by
    simp [outgoing_shift]
  rw [norm_sub_rev,he] at h₁
  rw [he] at h₂
  exact abs_sub_le_iff.mpr ⟨h₂,h₁⟩

theorem momentJump_square (hγ : VerySoft γ) (hb : b.Folded)
    (hw : ∀ z, W z ≤ full b γ z) (p : Pair) :
    (∫ σ, W (p,σ) * momentJump γ p σ ^ 2 ∂surface) ≤
      2048*b.betaTwo * (softMoment γ p.1 + softMoment γ p.2) := by
  have hx := (radial_moment hγ p).trans
    (mul_le_mul_of_nonneg_left (pairWeight_le hγ p) two_pos.le)
  refine (angular_shift_square hb hw (momentJump_le hγ p)).trans ?_
  rw [mul_pow,mul_pow]
  linarith only [mul_le_mul_of_nonneg_left hx b.second_pos.le]

end FengWangKac.Boltzmann
