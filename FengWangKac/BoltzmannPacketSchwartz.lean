import FengWangKac.BoltzmannPacketSuperposition
import Mathlib.Analysis.Distribution.SchwartzSpace

/-! # Schwartz regularity of the translated packet mixture -/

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

theorem Regular.superpose_order [CompleteSpace E] (hP : Regular B P₀) (hB : 1 ≤ B)
    (hΛ : Sites Λ) (n : ℕ) : ContDiff ℝ n (superpose Λ P₀) := by
  induction n generalizing E with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun v => (hP.derivative hB hΛ v).continuousAt
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    refine ⟨fun v => (hP.derivative hB hΛ v).differentiableAt,by simp,?_⟩
    rw [hP.fderiv hB hΛ]
    exact ih hP.next

theorem Regular.superpose_smooth [CompleteSpace E] (hP : Regular B P₀) (hB : 1 ≤ B)
    (hΛ : Sites Λ) : ContDiff ℝ ∞ (superpose Λ P₀) :=
  contDiff_infty.mpr fun n => hP.superpose_order hB hΛ n

theorem Regular.decay [CompleteSpace E] (hP : Regular B P₀) (hB : 1 ≤ B)
    (hΛ : Sites Λ) (k n : ℕ) :
    ∃ C : ℝ, ∀ x, ‖x‖^k * ‖iteratedFDeriv ℝ n (superpose Λ P₀) x‖ ≤ C := by
  induction n generalizing E with
  | zero =>
    obtain ⟨C,hc,hC⟩ := hP.gaussian hB hΛ
    obtain ⟨D,hD,hd⟩ := polynomial_gaussian k (show (0:ℝ) < 1/512 by norm_num)
    refine ⟨D*C,fun x => ?_⟩
    rw [norm_iteratedFDeriv_zero]
    refine (mul_le_mul (hd _ (norm_nonneg x)) (hC x) (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [neg_mul,Real.exp_neg]
    field_simp
  | succ n ih =>
    simp only [← norm_iteratedFDeriv_fderiv,hP.fderiv hB hΛ]
    exact ih hP.next

def blend (B : ℝ) (Λ : Measure (ℝ × Velocity)) := superpose Λ (shape B)

def Sites.schwartz (hΛ : Sites Λ) (hB : 1 ≤ B) : SchwartzMap Velocity ℝ where
  toFun := blend B Λ
  smooth' := (regular_shape B).superpose_smooth hB hΛ
  decay' := (regular_shape B).decay hB hΛ

theorem Sites.schwartz_eq (hΛ : Sites Λ) (hB : 1 ≤ B) :
    (hΛ.schwartz hB : Velocity → ℝ) = blend B Λ := rfl

end Packets

end FengWangKac.Boltzmann
