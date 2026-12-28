import FengWangKac.LandauBootstrapJoint

/-! # Uniform bounds on the Coulomb coefficients and all their spatial jets -/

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

theorem Layer.coefficient (h : Layer 2 U u) (p q : Velocity) :
    Layer 0 U (fun t => potential p q (u t)) where
  spatial := by
    constructor
    · intro t ht
      refine Walk.smooth_of_words fun I => ?_
      rw [h.potential_word ht]
      obtain ⟨K,_,hk⟩ := (h.tail I).bounds 1
      exact fun x => (potential_derivative ((h.tail I).spatial.regular _ ht) (hk t ht)
        p q x).differentiableAt
    · intro I
      exact ((h.tail I).joint p q).congr fun z hz => congrFun (h.potential_word hz.1 p q I) z.2
  bounds n := by
    obtain ⟨K,hK,hk⟩ := h.bounds n
    have := cost_nonneg
    refine ⟨‖p‖*‖q‖*K*cost+1,by positivity,?_⟩
    intro t ht I hi x
    have hb : Bounded (partialD I (u t)) K := hk t ht I hi
    rw [h.potential_word ht,show weight 0 x = 1 by simp [weight],mul_one]
    exact (hb.bilinear ((h.tail I).spatial.regular _ ht).continuous x p q).trans
      (le_add_of_nonneg_right zero_le_one)

end Bootstrap

end Landau

end FengWangKac
