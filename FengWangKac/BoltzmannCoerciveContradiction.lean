import FengWangKac.BoltzmannCoerciveCore

/-! # No sequence of unit entropy can have summable normalized production -/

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
variable {scale : ℕ → ℝ} {seq' : ℕ → Velocity → ℝ}

theorem Trial.reduce (d : Trial c C a A g f r) (hR : Absorbs c C a A R) :
    1 ≤ tailPrice c C a A * (r^2 * production f) + 2 * (r^2 * core R f g) := by
  have ht := reduce_to_core d.bounds d.base d.law d.eqm d.entropy_int d.prod_int hR
  linarith only [d.unit,mul_le_mul_of_nonneg_left ht (sq_nonneg r)]

theorem Converges.impossible (d : Converges c C a A g seq scale h) : False := by
  obtain ⟨R,hR,ht⟩ := d.radius
  have hr : 1 ≤ R := le_trans (by norm_num : (1:ℝ) ≤ 2) hR.1
  have h₁ := d.finite.tendsto_atTop_zero.const_mul (tailPrice c C a A)
  have h₂ := (((d.error_limit hr).const_mul (2*C)).const_add (1/8)).add_const
    (2 * ∫ v, outer C a R h v)
  have he := h₁.add (h₂.const_mul 2)
  have hx := le_of_tendsto_of_tendsto (tendsto_const_nhds (x := (1:ℝ))) he
    (Eventually.of_forall fun n => ((d.trial n).reduce hR).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (d.core_le hr n) zero_le_two)))
  linarith only [ht,hx]

theorem Vanishing.impossible (d : Vanishing c C a A g seq scale) : False := by
  obtain ⟨_,_,_,hh⟩ := d.extract
  exact hh.impossible

end HardRelaxation

end FengWangKac.Boltzmann
