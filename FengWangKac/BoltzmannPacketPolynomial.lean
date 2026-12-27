import FengWangKac.BoltzmannPacketData
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! # Polynomial bounds in packet scale and distance from the center -/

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

def size (R : ℝ) (x : Velocity) := 1 + R + ‖x‖
def unitWeight (_ : ℝ) (_ : Velocity) : ℝ := 1

theorem size_one (hr : 0 ≤ R) (x : Velocity) : 1 ≤ size R x :=
  le_add_of_le_of_nonneg (le_add_of_nonneg_right hr) (norm_nonneg _)

theorem size_pos (hr : 0 ≤ R) (x : Velocity) : 0 < size R x := one_pos.trans_le (size_one hr x)

/-- The estimate is uniform in the choice of packet and its center. -/
def Grows (w P : ℝ → Velocity → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, ∀ R : ℝ, 0 ≤ R → ∀ x, P R x ≤ C*size R x^k*|w R x|

namespace Grows

theorem mono (h₀ : Grows w₀ f₁) (hle : ∀ R : ℝ, 0 ≤ R → ∀ x, f₂ R x ≤ f₁ R x) :
    Grows w₀ f₂ := by
  obtain ⟨C,hC,k,hk⟩ := h₀
  exact ⟨C,hC,k,fun R hr x => (hle R hr x).trans (hk R hr x)⟩

theorem self (w₀ : ℝ → Velocity → ℝ) : Grows w₀ (fun R x => |w₀ R x|) :=
  ⟨1,one_pos.le,0,by simp⟩

theorem zero (w₀ : ℝ → Velocity → ℝ) : Grows w₀ (fun _ _ => 0) :=
  ⟨0,le_rfl,0,by simp⟩

theorem add (h₁ : Grows w₀ f₁) (h₂ : Grows w₀ f₂) :
    Grows w₀ (fun R x => f₁ R x + f₂ R x) := by
  obtain ⟨C,hC,k,hk⟩ := h₁
  obtain ⟨A,hA,l,hl⟩ := h₂
  refine ⟨C+A,add_nonneg hC hA,k+l,fun R hr x => ?_⟩
  rw [add_mul,add_mul]
  apply add_le_add
  · exact (hk R hr x).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (size_one hr x) (Nat.le_add_right _ _)) hC)
        (abs_nonneg _))
  exact (hl R hr x).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (size_one hr x) (Nat.le_add_left _ _)) hA)
      (abs_nonneg _))

theorem scale_by (h₀ : Grows w₀ f₁) (hc : 0 ≤ c) :
    Grows w₀ (fun R x => c*f₁ R x) := by
  obtain ⟨C,hC,k,hk⟩ := h₀
  exact ⟨c*C,mul_nonneg hc hC,k,fun R hr x =>
    (mul_le_mul_of_nonneg_left (hk R hr x) hc).trans_eq (by ring)⟩

theorem mul (h₁ : Grows w₀ f₁) (h₂ : Grows unitWeight f₂)
    (hp : ∀ R x, 0 ≤ f₂ R x) : Grows w₀ (fun R x => f₁ R x * f₂ R x) := by
  obtain ⟨C,hC,k,hk⟩ := h₁
  obtain ⟨A,hA,l,hl⟩ := h₂
  refine ⟨C*A,mul_nonneg hC hA,k+l,fun R hr x => ?_⟩
  have := size_pos hr x
  refine (mul_le_mul (hk R hr x) (hl R hr x) (hp _ _) (by positivity)).trans_eq ?_
  rw [unitWeight,abs_one,mul_one,pow_add]
  ring

theorem sum {ι : Type*} {g : ι → ℝ → Velocity → ℝ} (I : Finset ι)
    (hg : ∀ i ∈ I, Grows w₀ (g i)) : Grows w₀ (fun R x => ∑ i ∈ I, g i R x) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using zero w₀
  | @insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hg i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => hg j (Finset.mem_insert_of_mem hj))

end Grows

end Packets

end FengWangKac.Boltzmann
