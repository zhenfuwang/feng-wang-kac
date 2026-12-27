import FengWangKac.BoltzmannLogarithmicRate

/-! # A velocity moment of order minus gamma for the short-time estimate -/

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

def softOrder (γ : ℝ) := -(γ+2)/2

def softMoment (γ : ℝ) (v : Velocity) := linearEnergy v ^ (1+softOrder γ)

def pairWeight (γ : ℝ) (p : Pair) := pairSize p ^ (1+softOrder γ)

theorem VerySoft.order (hγ : VerySoft γ) : softOrder γ ∈ Icc 0 1 := by
  unfold softOrder
  constructor <;> linarith only [hγ.1,hγ.2]

theorem continuous_softMoment (γ : ℝ) : Continuous (softMoment γ) := by
  exact (show Continuous linearEnergy by unfold linearEnergy; fun_prop).rpow_const
    (fun v => Or.inl (linearEnergy_pos v).ne')

theorem softMoment_pos (γ : ℝ) (v : Velocity) : 0 < softMoment γ v :=
  Real.rpow_pos_of_pos (linearEnergy_pos _) _

theorem softMoment_one (hγ : VerySoft γ) (v : Velocity) : 1 ≤ softMoment γ v :=
  Real.one_le_rpow (linearEnergy_one _) (add_nonneg zero_le_one hγ.order.1)

theorem softMoment_upper (hγ : VerySoft γ) (v : Velocity) :
    softMoment γ v ≤ linearEnergy v ^ 2 := by
  rw [← Real.rpow_two]
  exact Real.rpow_le_rpow_of_exponent_le (linearEnergy_one _) (by linarith only [hγ.order.2])

theorem pairWeight_pos (γ : ℝ) (p : Pair) : 0 < pairWeight γ p :=
  Real.rpow_pos_of_pos (pairSize_pos _) _

theorem pairWeight_le (hγ : VerySoft γ) (p : Pair) :
    pairWeight γ p ≤ 4*(softMoment γ p.1 + softMoment γ p.2) := by
  let r := max (linearEnergy p.1) (linearEnergy p.2)
  have hr : 0 ≤ r := le_trans (linearEnergy_pos _).le (le_max_left _ _)
  have he : pairSize p ≤ 2*r := by
    unfold r pairSize energy linearEnergy
    linarith only [le_max_left (1+‖p.1‖^2) (1+‖p.2‖^2),
      le_max_right (1+‖p.1‖^2) (1+‖p.2‖^2)]
  have hu : 0 ≤ 1+softOrder γ := add_nonneg zero_le_one hγ.order.1
  refine (Real.rpow_le_rpow (pairSize_pos _).le he hu).trans ?_
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hr]
  apply mul_le_mul _ _ (Real.rpow_nonneg hr _) (by norm_num)
  · refine (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (by linarith only [hγ.order.2] : 1+softOrder γ ≤ 2)).trans ?_
    norm_num
  rcases le_total (linearEnergy p.1) (linearEnergy p.2) with h|h
  · rw [show r = linearEnergy p.2 from max_eq_right h]
    exact le_add_of_nonneg_left (softMoment_pos _ _).le
  rw [show r = linearEnergy p.1 from max_eq_left h]
  exact le_add_of_nonneg_right (softMoment_pos _ _).le

theorem radialFactor_order (γ : ℝ) (hr : 0 < r) :
    radialFactor γ r = (r^2) ^ (-softOrder γ) := by
  rw [radialFactor_eq γ hr,← Real.rpow_two,← Real.rpow_mul hr.le,softOrder]
  congr 1
  ring

end FengWangKac.Boltzmann
