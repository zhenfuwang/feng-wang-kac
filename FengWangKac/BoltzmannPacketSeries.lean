import FengWangKac.BoltzmannPacketSlice

/-! # Summable weights on the lacunary scales -/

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
variable {g : Velocity → ℝ} {v w ξ η : Velocity}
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
variable {U' V' a' b' c' d' : Configuration n}
variable {P₁ P₂ : Pair → ℝ} {A₁ A₂ : Set Pair} {T₁ T₂ : ℝ} {x₀ y₀ z₀ : Velocity}
open scoped ContDiff
variable {H₁ H₂ H₃ : Set Velocity} {A₃ A₄ : Set Pair}

namespace Packets
open Matching
variable {j₀ k₀ : ℕ} {ε₀ δ₀ : ℝ}
open InformationTheory
variable {π₁ : ℕ → ℝ → Measure Velocity} {X : ∀ n, 2 ≤ n → ℝ → State n}
variable {U₁ U₂ : Set ℝ} {S₁ S₂ : Set Direction}
variable {μ₁ μ₂ μ₃ μ₄ : Measure Velocity} {G₁ G₂ : Pair → ℝ} {A₀ : ℝ}
variable {curve : ℝ → Measure Velocity}
variable {N j₁ m₁ : ℕ} {w₀ f₁ f₂ f₃ : ℝ → Velocity → ℝ} {P₀ P₃ : ℝ → Velocity → E}
variable {x₃ : Velocity} {b₀' : ℝ}
variable {Λ Λ₁ Λ₂ : Measure (ℝ × Velocity)} {a₁ : ℝ × Velocity}

theorem scale_index (j : ℕ) : (j:ℝ)+1 ≤ scale j := by
  induction j with
  | zero => simp [scale]
  | succ j h =>
    rw [scale_succ,Nat.cast_succ]
    linarith [scale_one j]

theorem decay_sum (ha : 0 < a) : Summable (fun j => exp (-a*scale j^2)) := by
  have hg := summable_geometric_of_lt_one (exp_pos (-a)).le
    (exp_lt_one_iff.mpr (neg_neg_of_pos ha))
  refine hg.of_nonneg_of_le (fun _ => (exp_pos _).le) (fun j => ?_)
  rw [← Real.exp_nat_mul,Real.exp_le_exp,mul_comm (j:ℝ)]
  exact mul_le_mul_of_nonpos_left (by nlinarith [scale_index j,scale_one j]) (by linarith)

theorem poly_decay_sum (N : ℕ) (ha : 0 < a) :
    Summable (fun j => scale j^N * exp (-a*scale j^2)) := by
  obtain ⟨C,hc,hC⟩ := polynomial_gaussian N (half_pos ha)
  refine ((decay_sum (half_pos ha)).mul_left C).of_nonneg_of_le
    (fun j => mul_nonneg (pow_nonneg (scale_pos _).le _) (exp_pos _).le) (fun j => ?_)
  refine (mul_le_mul_of_nonneg_right (hC _ (scale_pos j).le) (exp_pos _).le).trans_eq ?_
  rw [mul_assoc,← Real.exp_add]
  ring_nf

def siteWeight (R : ℝ) := packetMass R * R^3

theorem siteWeight_pos (hr : 0 < R) : 0 < siteWeight R := by
  unfold siteWeight packetMass
  positivity

theorem weighted_sum :
    Summable (fun j => siteWeight (scale j)* (2*exp (scale j^2/2))) := by
  refine ((poly_decay_sum 3 (by norm_num : (0:ℝ) < 1/2)).mul_left 2).congr (fun j => ?_)
  unfold siteWeight packetMass
  rw [mul_comm (exp _),mul_mul_mul_comm,← exp_add]
  ring_nf

end Packets

end FengWangKac.Boltzmann
