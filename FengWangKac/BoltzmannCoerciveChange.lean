import FengWangKac.BoltzmannCoerciveIntegrable

/-! # Invertible linear changes of velocities and pairs -/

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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {T : E → E}

def Change {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (T : E → E) :=
  ∃ e : E ≃ₗ[ℝ] E, ∀ x, T x = e x

theorem change_of_linear (T : E → E) (ha : ∀ x y, T (x+y) = T x + T y)
    (hs : ∀ (r : ℝ) x, T (r • x) = r • T x) (hz : ∀ x, T x = 0 → x = 0) :
    Change T := by
  let L : E →ₗ[ℝ] E := { toFun := T, map_add' := ha, map_smul' := hs }
  have hi : Function.Injective L := by
    intro x y h
    exact sub_eq_zero.mp (hz (x-y) (show L (x-y) = 0 by rw [map_sub,h,sub_self]))
  exact ⟨LinearEquiv.ofBijective L ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩,fun _ => rfl⟩

theorem Change.continuous (h : Change T) : Continuous T := by
  obtain ⟨e,he⟩ := h
  rw [funext he]
  exact e.toContinuousLinearEquiv.continuous

omit [FiniteDimensional ℝ E] in
theorem Change.add (h : Change T) (x y) : T (x+y) = T x + T y := by
  obtain ⟨e,he⟩ := h
  rw [he,he,he,map_add]

theorem Change.control (h : Change T) :
    ∃ K : ℝ, 1 ≤ K ∧ (∀ x, ‖T x‖ ≤ K*‖x‖) ∧
      ∀ y, ∃ x, T x = y ∧ ‖x‖ ≤ K*‖y‖ := by
  obtain ⟨e,he⟩ := h
  let A := e.toContinuousLinearEquiv.toContinuousLinearMap
  let B := e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  refine ⟨max 1 (max ‖A‖ ‖B‖),le_max_left _ _,fun x => ?_,fun y => ?_⟩
  · rw [he]
    exact (A.le_opNorm x).trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) (norm_nonneg _))
  refine ⟨e.symm y,by rw [he,e.apply_symm_apply],?_⟩
  exact (B.le_opNorm y).trans (mul_le_mul_of_nonneg_right
    ((le_max_right _ _).trans (le_max_right _ _)) (norm_nonneg _))

end HardRelaxation

end FengWangKac.Boltzmann
