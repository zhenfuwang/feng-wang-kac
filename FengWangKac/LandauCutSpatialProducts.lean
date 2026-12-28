import FengWangKac.LandauCutSpatial

/-! # Ordered products and contractions preserve joint spatial regularity -/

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

variable {U : Set ℝ}

theorem Spatial.terms (h : Spatial U u) (h' : Spatial U b) (l : List Split) :
    ContinuousOn (fun z : ℝ × Velocity => Ordered.terms (u z.1) (b z.1) l z.2) (U ×ˢ univ) := by
  induction l with
  | nil => exact continuousOn_const
  | cons p l ih => exact ((h.joint p.1).mul (h'.joint p.2)).add ih

theorem Spatial.mul (h : Spatial U u) (h' : Spatial U b) :
    Spatial U (fun t v => u t v * b t v) where
  regular t ht := (h.regular t ht).mul (h'.regular t ht)
  joint I := by
    refine (((h.joint []).mul (h'.joint I)).add (h.terms h' (splits I))).congr ?_
    intro z hz
    exact congrFun (Ordered.product (Ordered.jets_of_smooth _ (h.regular z.1 hz.1))
      (Ordered.jets_of_smooth _ (h'.regular z.1 hz.1)) (I := I) le_rfl) z.2

theorem Spatial.contract {A : ℝ → Entries}
    (ha : ∀ i j, Spatial U (fun t => A t i j)) (h : Spatial U u) :
    Spatial U (fun t => Higher.contract (A t) (u t)) :=
  Spatial.sum (F := fun i t x => ∑ j, A t i j x * partialD [i,j] (u t) x)
    fun i => Spatial.sum (F := fun j t x => A t i j x * partialD [i,j] (u t) x)
      fun j => (ha i j).mul (h.tail [i,j])

theorem Spatial.reaction (h : Spatial U u) (hf : ContDiff ℝ ∞ f) :
    Spatial U (fun t => Walk.reaction f (u t)) :=
  (Spatial.fixed U hf).mul (h.mul h)

end Cut

end Landau

end FengWangKac
