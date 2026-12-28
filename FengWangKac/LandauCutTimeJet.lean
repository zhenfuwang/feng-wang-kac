import FengWangKac.LandauCutPrimitiveJet

/-! # Time derivatives of spatial jets up to the final endpoint -/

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

theorem primitive_time (hc : ContinuousOn Q (Icc s T)) (ht : t ∈ Icc s T)
    (he : ∀ r ∈ Icc s T, P r = A + ∫ p in s..r, Q p) :
    HasDerivWithinAt P (Q t) (Icc s T) t := by
  have hi : IntervalIntegrable Q volume s t :=
    (hc.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  have hm : StronglyMeasurableAtFilter Q (𝓝[Icc s T] t) :=
    ⟨Icc s T,self_mem_nhdsWithin,hc.aestronglyMeasurable measurableSet_Icc⟩
  letI : Fact (t ∈ Icc s T) := ⟨ht⟩
  have hd := intervalIntegral.integral_hasDerivWithinAt_right (s := Icc s T) hi hm (hc _ ht)
  exact (hd.const_add A).congr (fun _ hr => he _ hr) (he _ ht)

theorem Spatial.jet_time (h : Spatial (Icc s T) b) (hf : ContDiff ℝ ∞ f)
    (he : ∀ r ∈ Icc s T, ∀ x, u r x = f x + ∫ p in s..r, b p x) (ht : t ∈ Icc s T)
    (I : Word) (x : Velocity) :
    HasDerivWithinAt (fun r => partialD I (u r) x) (partialD I (b t) x) (Icc s T) t := by
  apply primitive_time (A := partialD I f x) ((h.tail I).time x) ht
  intro r hr
  exact (h.mono (Icc_subset_Icc_right hr.2)).integrated_word hr.1 hf (he r hr) I x

theorem Solution.jet_time (hu : Solution ε R B T f u τ)
    (ht : t ∈ Icc 0 τ) (I : Word) (x : Velocity) :
    HasDerivWithinAt (fun r => partialD I (u r) x)
      (partialD I (rhs ε R (u t)) x) (Icc 0 τ) t :=
  hu.rhs_spatial.jet_time hu.start.smooth hu.integral ht I x

end Cut

end Landau

end FengWangKac
