import FengWangKac.BoltzmannCoerciveJacobian

/-! # Two orthogonal offset pairs in velocity space -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace HardRelaxation
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x y z x' y' z' U B' N P Q Y₀ η δ₀ μ₀ ξ ρ θ₀ h₀ k₀ : ℝ}
variable {u₀ u₁ v₀ v₁ w₀ w₁ z₀ z₁ : ℝ} {e : Event} {h : Velocity → ℝ}
variable {zv : Velocity} {seq : ℕ → Velocity → ℝ}
open Metric
variable {U₀ : Orthogonal} {T₀ T₁ T₂ : Velocity → Velocity} {w' v' z'v : Velocity}
variable {κ : Velocity → ℝ} {φ : ℕ → ℕ} {μ' : Measure Pair}

abbrev Offset := Velocity →ₗ[ℝ] Velocity

def twist : Offset where
  toFun z := !₂[0,-z 2,z 1]
  map_add' v w := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' r v := by ext i; fin_cases i <;> simp

def shear : Offset where
  toFun z := !₂[z 0,z 1 + z 2,z 2]
  map_add' v w := by ext i; fin_cases i <;> simp; ring
  map_smul' r v := by ext i; fin_cases i <;> simp [mul_add]

def transverse : Offset where
  toFun z := !₂[-(z 1+z 2),z 0,0]
  map_add' v w := by ext i; fin_cases i <;> simp; ring
  map_smul' r v := by ext i; fin_cases i <;> simp [mul_add]

theorem twist_perp (z : Velocity) : ⟪z,twist z⟫_ℝ = 0 := by
  simp [PiLp.inner_apply,Fin.sum_univ_three,twist]
  ring

theorem shear_perp (z : Velocity) : ⟪shear z,transverse z⟫_ℝ = 0 := by
  simp [PiLp.inner_apply,Fin.sum_univ_three,shear,transverse]
  ring

end HardRelaxation

end FengWangKac.Boltzmann
