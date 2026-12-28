import FengWangKac.LandauCutEquation

/-! # Uniformly decaying spatial jets on an open time interval -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac
namespace Landau
open Bernstein Higher HigherBernstein

variable {t T s τ r K M C c B L R A d m α β δ ε η a₀ b₀ y₀ X Y V : ℝ}
variable {v w x y z p q ξ ζ : Velocity} {f g h ψ : Velocity → ℝ}
variable {u b l : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
variable {S : DiffusionFrame} {a : InitialBounds} {i j k : Fin 3}
variable {I J : Word} {n N k₀ m₀ j₀ i₀ : ℕ} {P Q : ℝ → ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace Bootstrap

open Cut
variable {U : Set ℝ} {F : ℝ → Velocity → ℝ}

structure Layer (m : ℕ) (U : Set ℝ) (u : ℝ → Velocity → ℝ) : Prop where
  spatial : Spatial U u
  bounds : ∀ n, ∃ K > (0:ℝ), ∀ t ∈ U, Decay n m K (u t)

theorem Layer.tail (h : Layer m₀ U u) (I : Word) : Layer m₀ U (fun t => partialD I (u t)) where
  spatial := h.spatial.tail I
  bounds n := by
    obtain ⟨K,hK,hk⟩ := h.bounds (n+I.length)
    refine ⟨K,hK,?_⟩
    intro t ht J hj x
    rw [← Ordered.derivative_append]
    exact hk t ht _ (by rw [List.length_append]; omega) x

theorem Layer.add (h : Layer m₀ U u) (h' : Layer m₀ U b) :
    Layer m₀ U (fun t x => u t x + b t x) where
  spatial := h.spatial.add h'.spatial
  bounds n := by
    obtain ⟨K,hK,hk⟩ := h.bounds n
    obtain ⟨L,hL,hl⟩ := h'.bounds n
    refine ⟨K+L,by positivity,?_⟩
    intro t ht J hj x
    rw [Walk.add_word (h.spatial.regular _ ht) (h'.spatial.regular _ ht),add_mul]
    exact (abs_add_le _ _).trans (add_le_add (hk _ ht _ hj x) (hl _ ht _ hj x))

theorem Layer.smul (h : Layer m₀ U u) (A : ℝ) : Layer m₀ U (fun t x => A*u t x) where
  spatial := (Spatial.fixed _ contDiff_const).mul h.spatial
  bounds n := by
    obtain ⟨K,hK,hk⟩ := h.bounds n
    refine ⟨|A| * K+1,by positivity,?_⟩
    intro t ht I hi x
    rw [Walk.scale_word (h.spatial.regular _ ht),abs_mul]
    refine (mul_le_mul_of_nonneg_left (hk t ht I hi x) (abs_nonneg A)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (weight_pos _ _).le

end Bootstrap

end Landau

end FengWangKac
