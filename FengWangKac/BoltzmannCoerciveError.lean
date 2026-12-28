import FengWangKac.BoltzmannCoerciveBudget

/-! # The Gaussian remainder has the same integral before and after the collision -/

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

def errorFactor (a : ℝ) := 4 * surface.real univ * volumeFactor a

theorem errorFactor_nonneg (a : ℝ) : 0 ≤ errorFactor a :=
  mul_nonneg (mul_nonneg (by norm_num) measureReal_nonneg) (volumeFactor_nonneg _)

theorem error_integral (ha : 0 < a) (hd : ∀ v, 0 ≤ density f g v)
    (hi : Integrable (density f g)) :
    Expected events (error a f g) (errorFactor a * entropy f g) := by
  let P := fun p => pairBell a p * pairContrast f g p
  let U := fun e : Event => P (before e)
  let B := surface.real univ * (2*volumeFactor a*entropy f g)
  have h := pair_weight ha hd hi
  have hu : Expected events U B := by
    refine ⟨h.integrable.comp_fst surface,?_⟩
    refine (integral_fun_fst (μ := (volume : Measure Pair)) (ν := surface) P).trans_le ?_
    exact mul_le_mul_of_nonneg_left h.le measureReal_nonneg
  have hv : Expected events (U ∘ reversal) B :=
    ⟨reversal_preserving.integrable_comp_of_integrable hu.integrable,
      (reversal_preserving.integral_comp' U).trans_le hu.le⟩
  have he : error a f g = fun e => U e + (U ∘ reversal) e := by
    funext e
    simp only [error,sumContrast,Function.comp_apply,U,P,before_reverse,mul_add]
    simp only [pairBell,before,after,energy_outgoing]
  rw [he]
  exact (hu.add hv).trans (by unfold B errorFactor; linarith)

end HardRelaxation

end FengWangKac.Boltzmann
