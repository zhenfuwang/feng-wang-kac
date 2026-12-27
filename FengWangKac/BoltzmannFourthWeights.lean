import FengWangKac.BoltzmannFourthScale

/-! # A decreasing-weight recursion for the full sequence of observed velocities -/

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
variable {hf : PositiveDensity f} {g₁ : Velocity → ℝ} {g₂ : Pair → ℝ}
variable {B₁ B₂ B₃ κ₀ : ℝ} {r₀ r₁ r₂ r₃ : ℝ}
variable {N m₀ k₀ j₀ l₀ : ℕ} {U₁ : Configuration 1 → ℝ}
variable {Q : Configuration m₀ → ℝ}
variable {g₁' : Velocity → ℝ} {g₂' : Pair → ℝ}

def fourthWeight (l : ℝ) := l*(l+1)/2

def carriedCost (M r l τ S T d x H : ℝ) : Prop :=
  fourthWeight l * T + l^2/4*d + 2*M*r*l*x ≤
    3*M*r*H + (M*fourthWeight l*τ + l*(2*M+256*S))

theorem carried_base {M r τ S T d x H : ℝ} (hM : 0 ≤ M) (hr : 1 ≤ r)
    (ht : 0 ≤ τ) (hs : 0 ≤ S) (hd : 0 ≤ d) (hx : 0 ≤ x) (hh : x ≤ H)
    (hu : T ≤ M*(H+2)-d) : carriedCost M r 1 τ S T d x H := by
  have hp := one_pos.trans_le hr
  have he := hx.trans hh
  unfold carriedCost fourthWeight
  linarith only [hu,hd,hs,mul_nonneg hM ht,mul_le_mul_of_nonneg_left hh
    (mul_nonneg hM hp.le),mul_le_mul_of_nonneg_right hr (mul_nonneg hM he)]

private theorem weight_increment {l d e : ℝ} (hl : 2 ≤ l) (hd : 0 ≤ d) (he : d ≤ e) :
    l*(l/16*(e-d)-d) + l^2/4*d ≤ (l-1)^2/4*e := by
  have hx : l*(l/16) ≤ (l-1)^2/4 := by
    nlinarith only [hl,sq_nonneg (l-2)]
  have hy : l^2/4-l ≤ (l-1)^2/4 := by linarith only [hl]
  linarith only [mul_le_mul_of_nonneg_right hx (sub_nonneg.mpr he),
    mul_le_mul_of_nonneg_right hy hd]

theorem carried_step {M r l τ S T d e x H I : ℝ} (hM : 0 ≤ M)
    (hl : 2 ≤ l) (hr : l ≤ r) (hd : 0 ≤ d) (he : d ≤ e) (hx : 0 ≤ x) (hi : 0 ≤ I)
    (hu : T ≤ M*(x+r*I+1/r+τ) + (l/16*(e-d) + 16/(l/16)*S - d))
    (ih : carriedCost M r (l-1) τ S T e (x+I) (H-x)) :
    carriedCost M r l τ S T d x H := by
  have hp : 0 < l := by linarith
  have hq := hp.trans_le hr
  have h₁ : l*(1/r) ≤ 1 := by rw [← mul_div_assoc,mul_one,div_le_one hq]; exact hr
  have h₂ : l*(16/(l/16)*S) = 256*S := by field_simp; ring
  have h₃ : l ≤ 2*(l-1) := by linarith
  unfold carriedCost fourthWeight at ih ⊢
  linarith only [ih,weight_increment hl hd he,mul_le_mul_of_nonneg_left hu hp.le,
    mul_le_mul_of_nonneg_left h₁ hM,h₂,mul_le_mul_of_nonneg_right hr (mul_nonneg hM hx),
    mul_le_mul_of_nonneg_right h₃ (show 0 ≤ M*r*I by positivity),hM]

theorem carried_finish {M r τ S J d x H : ℝ} (hM : 0 ≤ M) (hr : 2 ≤ r)
    (hd : 0 ≤ d) (hx : 0 ≤ x) (hh : 0 ≤ H) (ht : 0 ≤ τ)
    (hu : carriedCost M r (r-1) τ S (2*J) d x (r*H)) :
    J ≤ 6*M*H + M*τ + (2*M+256*S)/r := by
  have hp : 0 < r := by linarith only [hr]
  have hq : 0 < r-1 := by linarith only [hr]
  have he : r ≤ 2*(r-1) := by linarith only [hr]
  rw [← sub_le_iff_le_add',le_div_iff₀ hp,← mul_le_mul_iff_right₀ hq]
  unfold carriedCost fourthWeight at hu
  linarith only [hu,show 0 ≤ (r-1)^2*d by positivity,
    show 0 ≤ M*r*(r-1)*x by positivity,show 0 ≤ M*r*(r-1)*τ by positivity,
    mul_le_mul_of_nonneg_right he (show 0 ≤ M*r*H by positivity)]

end FengWangKac.Boltzmann
