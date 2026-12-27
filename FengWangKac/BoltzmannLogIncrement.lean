import FengWangKac.BoltzmannLogTaylor

/-! # Two complementary controls of the change of pair log density -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p : Pair} {σ ζ : Direction} {V Ξ : Configuration n} {ε : ℝ}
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
open scoped ContDiff

def logLinear (f : Velocity → ℝ) (p : Pair) :=
  fderiv ℝ (logDensity f) p.1 - fderiv ℝ (logDensity f) p.2

namespace LogSlice

theorem log_linear (h : LogSlice f c C a A L) (p : Pair) :
    ‖logLinear f p‖ ≤ L * pairSize p * speed p :=
  h.logControl.variation _ (pairSize_one p) _ (pairSize_left p) _ (pairSize_right p)

theorem log_shift (h : LogSlice f c C a A L) (p : Pair) (σ : Direction) :
    |logIncrement f p σ| ≤ 2*L*√(pairSize p)*‖shift p σ‖ := by
  have hl := h.logControl.increment (pairSize_one p) (shifted_left p σ)
    (show p.1 ∈ energyBall (pairSize p) from pairSize_left p)
  have hr := h.logControl.increment (pairSize_one p) (shifted_right p σ)
    (show p.2 ∈ energyBall (pairSize p) from pairSize_right p)
  rw [add_sub_cancel_left] at hl
  rw [sub_right_comm,sub_self,zero_sub,norm_neg] at hr
  rw [logIncrement_eq h.density]
  exact (abs_add_le _ _).trans ((add_le_add hl hr).trans_eq (by ring))

theorem log_remainder (h : LogSlice f c C a A L) (p : Pair) (σ : Direction) :
    |logIncrement f p σ - logLinear f p (shift p σ)| ≤ 2*L*pairSize p*‖shift p σ‖^2 := by
  have hl := h.logControl.remainder (pairSize_one p) (shifted_left p σ)
    (show p.1 ∈ energyBall (pairSize p) from pairSize_left p)
  have hr := h.logControl.remainder (pairSize_one p) (shifted_right p σ)
    (show p.2 ∈ energyBall (pairSize p) from pairSize_right p)
  rw [add_sub_cancel_left] at hl
  rw [sub_right_comm p.2,sub_self,zero_sub,norm_neg,map_neg] at hr
  rw [logIncrement_eq h.density,logLinear,ContinuousLinearMap.sub_apply]
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp hl).1,(abs_le.mp hl).2,
    (abs_le.mp hr).1,(abs_le.mp hr).2]

theorem log_speed (h : LogSlice f c C a A L) (p : Pair) (σ : Direction) :
    |logIncrement f p σ| ≤ 3*L*pairSize p*speed p*‖shift p σ‖ := by
  have he := ((logLinear f p).le_opNorm (shift p σ)).trans
    (mul_le_mul_of_nonneg_right (h.log_linear p) (norm_nonneg _))
  rw [Real.norm_eq_abs] at he
  have hl := h.logControl.nonneg
  have hp := pairSize_pos p
  have hr := h.log_remainder p σ
  have hs := mul_le_mul_of_nonneg_left (shift_le_speed p σ)
    (by positivity : 0 ≤ 2*L*pairSize p*‖shift p σ‖)
  refine (abs_le.mpr ⟨?_,?_⟩) <;> linarith only [hs,(abs_le.mp he).1,(abs_le.mp he).2,
    (abs_le.mp hr).1,(abs_le.mp hr).2]

theorem log_mirror (h : LogSlice f c C a A L) (p : Pair) (σ : Direction) :
    |reflectedLog f p σ| ≤ 3*L*pairSize p*speed p^2*(1-dot (incoming p) σ) := by
  let ζ := mirror (incoming p) σ
  have h₁ := h.log_remainder p σ
  have h₂ := h.log_remainder p ζ
  have hl := ((logLinear f p).le_opNorm (shift p σ + shift p ζ)).trans
    (mul_le_mul_of_nonneg_right (h.log_linear p) (norm_nonneg _))
  unfold ζ at hl h₂
  rw [map_add,Real.norm_eq_abs,shift_sum_norm] at hl
  rw [shift_square] at h₁ h₂
  rw [dot_mirror] at h₂
  unfold reflectedLog
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp h₁).1,(abs_le.mp h₁).2,(abs_le.mp h₂).1,
    (abs_le.mp h₂).2,(abs_le.mp hl).1,(abs_le.mp hl).2]

end LogSlice

end FengWangKac.Boltzmann
