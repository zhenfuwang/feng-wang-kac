import FengWangKac.BoltzmannCoerciveOffsets

/-! # Each surviving offset in the two collision identity is invertible -/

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

theorem change_offset (T : Offset) (hz : ∀ z, T z = 0 → z = 0) : Change T :=
  change_of_linear T (map_add T) (map_smul T) hz

theorem zero_of_three {z : Velocity} (h₀ : z 0 = 0) (h₁ : z 1 = 0) (h₂ : z 2 = 0) :
    z = 0 := by
  ext i
  fin_cases i <;> assumption

theorem id_change : Change (LinearMap.id : Offset) :=
  change_offset _ fun _ h => h

theorem id_twist_change : Change ((LinearMap.id : Offset) + twist) := by
  apply change_offset
  intro z h
  have h₀ := congrArg (fun y : Velocity => y 0) h
  have h₁ := congrArg (fun y : Velocity => y 1) h
  have h₂ := congrArg (fun y : Velocity => y 2) h
  simp [twist] at h₀ h₁ h₂
  exact zero_of_three (by linarith only [h₀,h₁,h₂]) (by linarith only [h₀,h₁,h₂])
    (by linarith only [h₀,h₁,h₂])

theorem twist_shear_change : Change (twist + shear) := by
  apply change_offset
  intro z h
  have h₀ := congrArg (fun y : Velocity => y 0) h
  have h₁ := congrArg (fun y : Velocity => y 1) h
  have h₂ := congrArg (fun y : Velocity => y 2) h
  simp [twist,shear] at h₀ h₁ h₂
  exact zero_of_three (by linarith only [h₀,h₁,h₂]) (by linarith only [h₀,h₁,h₂])
    (by linarith only [h₀,h₁,h₂])

theorem twist_transverse_change : Change (twist + transverse) := by
  apply change_offset
  intro z h
  have h₀ := congrArg (fun y : Velocity => y 0) h
  have h₁ := congrArg (fun y : Velocity => y 1) h
  have h₂ := congrArg (fun y : Velocity => y 2) h
  simp [twist,transverse] at h₀ h₁ h₂
  exact zero_of_three (by linarith only [h₀,h₁,h₂]) (by linarith only [h₀,h₁,h₂])
    (by linarith only [h₀,h₁,h₂])

theorem twist_sum_change : Change (twist + shear + transverse) := by
  apply change_offset
  intro z h
  have h₀ := congrArg (fun y : Velocity => y 0) h
  have h₁ := congrArg (fun y : Velocity => y 1) h
  have h₂ := congrArg (fun y : Velocity => y 2) h
  simp [twist,shear,transverse] at h₀ h₁ h₂
  exact zero_of_three (by linarith only [h₀,h₁,h₂]) (by linarith only [h₀,h₁,h₂])
    (by linarith only [h₀,h₁,h₂])

theorem shear_change : Change shear := by
  apply change_offset
  intro z h
  have h₀ := congrArg (fun y : Velocity => y 0) h
  have h₁ := congrArg (fun y : Velocity => y 1) h
  have h₂ := congrArg (fun y : Velocity => y 2) h
  simp [shear] at h₀ h₁ h₂
  exact zero_of_three (by linarith only [h₀,h₁,h₂]) (by linarith only [h₀,h₁,h₂])
    (by linarith only [h₀,h₁,h₂])

end HardRelaxation

end FengWangKac.Boltzmann
