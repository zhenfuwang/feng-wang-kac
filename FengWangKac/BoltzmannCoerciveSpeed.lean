import FengWangKac.BoltzmannCoerciveViolation

/-! # Controlling the size of a displacement by the relative speed -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace HardRelaxation
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t δ ε τ : ℝ}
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

variable {S T : Offset}

theorem Change.bilateral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {T : E → E} (h : Change T) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ x, ‖T x‖ ≤ K * ‖x‖ ∧ ‖x‖ ≤ K * ‖T x‖ := by
  obtain ⟨K,hK,ha,hb⟩ := h.control
  obtain ⟨e,he⟩ := h
  refine ⟨K,hK,fun x => ⟨ha x,?_⟩⟩
  obtain ⟨y,hy,hh⟩ := hb (T x)
  rw [he,he] at hy
  exact e.injective hy ▸ hh

theorem displacement (h : Change (positions S T)) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ p, ‖positions S T p‖ ≤ K * ‖p‖ ∧
      ‖p.2‖ ≤ K * speed (positions S T p) := by
  obtain ⟨K,hK,hb⟩ := h.bilateral
  refine ⟨K,hK,fun p => ⟨(hb p).1,?_⟩⟩
  let q : Pair := (-T p.2,p.2)
  have he : positions S T q = (relative (positions S T p),0) := by
    apply Prod.ext <;> simp only [relative,positions,q] <;> abel
  have ht := (hb q).2
  rw [he,Prod.norm_def,Prod.norm_def] at ht
  simp only [q,norm_zero,max_eq_left (norm_nonneg _)] at ht
  exact (le_max_right _ _).trans ht

theorem energy_from_norm (p : Pair) : energy p ≤ 2 * ‖p‖ ^ 2 := by
  rw [energy,Prod.norm_def,two_mul]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) _)
    (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _)

end HardRelaxation

end FengWangKac.Boltzmann
