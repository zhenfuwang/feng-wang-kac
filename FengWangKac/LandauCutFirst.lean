import FengWangKac.LandauCutPotential

/-! # A uniform bound on the matrix and its first spatial derivative -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac
namespace Landau
open Bernstein Higher HigherBernstein

variable {t T s τ r K M C c B L R A d m α β δ ε η a₀ b₀ y₀ X Y U V : ℝ}
variable {v w x y z p q ξ ζ : Velocity} {f g h ψ : Velocity → ℝ}
variable {u b l : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
variable {S : DiffusionFrame} {a : InitialBounds} {i j k : Fin 3}
variable {I J : Word} {n N k₀ m₀ j₀ i₀ : ℕ} {P Q : ℝ → ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace Cut

open Walk
variable {seq : ℕ → Velocity → ℝ} {φ : ℕ → ℕ} {ι : Type*} [Fintype ι]

def First (ε : ℝ) (f : Velocity → ℝ) (C : ℝ) : Prop :=
  ∀ i j x, bracket x * |entry ε f i j x| ≤ C ∧
    ∀ k, bracket x^2 * |D (basis k) (entry ε f i j) x| ≤ C

theorem entry_first (ha : 0 < A) : ∃ C : ℝ, 0 < C ∧ ∀ ⦃ε R f⦄, 0 < ε → 0 < R →
    Supported f R → Continuous f → (∀ w, |f w| ≤ A*weight 3 w) → First ε f C := by
  obtain ⟨K,hK,hk⟩ := kernel_near
  have := cost_nonneg
  refine ⟨4*K*A*cost+1,by positivity,?_⟩
  intro ε R f he hr hs hf hb i j x
  have hz := hk ε he i j
  constructor
  · simpa only [pow_one] using (potential hz.1 (by decide) hK.le ha.le hb x).trans
      (le_add_of_nonneg_right zero_le_one)
  intro k
  change bracket x^2 * |partialD [k] (entry ε f i j) x| ≤ _
  rw [entry,convolve_word hr hs hf (kernel_smooth he _ _)]
  exact (potential (hz.2 k) le_rfl hK.le ha.le hb x).trans (le_add_of_nonneg_right zero_le_one)

theorem uniform_first (hB : 0 < B) (T : ℝ) (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃ε R f u τ⦄, Solution ε R B T f u τ →
      (∀ x, f x ≤ K * weight 3 x) → ∀ t ∈ Icc 0 τ, First ε (u t) C := by
  obtain ⟨A,hA,ha⟩ := uniform_decay hB T (by decide : 2 ≤ 3) hK
  obtain ⟨C,hC,hc⟩ := entry_first hA
  refine ⟨C,hC,?_⟩
  intro ε R f u τ hu hf t ht
  have hr := hu.radius
  apply hc hu.core (by positivity) (hu.data t ht).support (hu.smooth ht).continuous
  intro w
  rw [abs_of_nonneg (hu.nonneg ht w)]
  exact ha hu hf t ht w

end Cut

end Landau

end FengWangKac
