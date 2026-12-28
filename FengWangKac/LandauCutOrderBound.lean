import FengWangKac.LandauCutOrder

/-! # Near and far estimates and convergence of the Coulomb kernel -/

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

def Singular (n : ℕ) (K : ℝ) (g : Velocity → ℝ) :=
  ∀ z, ‖z‖^n * |g z| ≤ K

theorem Singular.outside (h : Singular n K g) (hz : 1 ≤ ‖z‖) : |g z| ≤ K :=
  (le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ hz)).trans (h z)

theorem kernel_near : ∃ K : ℝ, 0 < K ∧ ∀ ε > (0:ℝ), ∀ i j : Fin 3,
    Singular 1 K (kernel ε (basis i) (basis j)) ∧
    ∀ k, Singular 2 K (D (basis k) (kernel ε (basis i) (basis j))) := by
  obtain ⟨K,hK,hk⟩ := kernel_uniform 1
  exact ⟨K,hK,fun ε he i j => ⟨hk ε he i j [] (by simp),fun k => hk ε he i j [k] le_rfl⟩⟩

theorem kernel_far (n : ℕ) : ∃ K : ℝ, 0 < K ∧ ∀ ε > (0:ℝ), ∀ i j : Fin 3,
    ∀ I : Word, I.length ≤ n → ∀ z, 1 ≤ ‖z‖ →
      |partialD I (kernel ε (basis i) (basis j)) z| ≤ K := by
  obtain ⟨K,hK,hk⟩ := kernel_uniform n
  refine ⟨K,hK,fun ε he i j I hi _ hz => ?_⟩
  exact Singular.outside (n := I.length+1) (hk ε he i j I hi) hz

theorem kernel_zero (p q z : Velocity) : kernel 0 p q z = ⟪p,coulomb z q⟫_ℝ := by
  by_cases h : z = 0
  · simp [h,kernel]
  rw [kernel_eq,damping,scalar,radius,zero_pow (by decide : 2 ≠ 0),zero_add,
    Real.sqrt_sq (norm_nonneg _),mul_inv_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr h)),mul_one]

theorem kernel_limit (p q z : Velocity) :
    Tendsto (fun s => kernel s p q z) (𝓝 0) (𝓝 ⟪p,coulomb z q⟫_ℝ) := by
  by_cases h : z = 0
  · simp [h,kernel]
  rw [← kernel_zero]
  apply ContinuousAt.tendsto
  have hz := norm_pos_iff.mpr h
  unfold kernel scalar radius
  fun_prop (disch := positivity)

end Cut

end Landau

end FengWangKac
