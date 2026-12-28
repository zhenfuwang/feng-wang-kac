import FengWangKac.BoltzmannCoerciveChange

/-! # The absolute Jacobian of a fixed linear substitution -/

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
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)] {T : E → E}

theorem Change.jacobian (h : Change T) :
    ∃ K > (0:ℝ), ∀ H : E → ℝ, Integrable H →
      Integrable (H ∘ T) ∧ (∫ x, H (T x)) = K * ∫ x, H x := by
  obtain ⟨e,he⟩ := h
  have hd : LinearMap.det e.toLinearMap ≠ 0 := by
    rw [← LinearEquiv.coe_det]
    exact e.det.ne_zero
  let G := e.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have hm : Measure.map G volume =
      ENNReal.ofReal |(LinearMap.det e.toLinearMap)⁻¹| • volume :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar _ hd
  refine ⟨_,abs_pos.mpr (inv_ne_zero hd),fun H hi => ?_⟩
  rw [funext he]
  refine ⟨(integrable_map_equiv G H).mp ?_,(integral_map_equiv G H).symm.trans ?_⟩
  · rw [hm]
    exact hi.smul_measure ENNReal.ofReal_ne_top
  rw [hm,integral_smul_measure,ENNReal.toReal_ofReal (abs_nonneg _),smul_eq_mul]

end HardRelaxation

end FengWangKac.Boltzmann
