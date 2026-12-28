import FengWangKac.LandauCutInterior

/-! # A calculus of jointly continuous spatial jets on time sets -/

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

structure Spatial (U : Set ℝ) (u : ℝ → Velocity → ℝ) : Prop where
  regular : ∀ t ∈ U, ContDiff ℝ ∞ (u t)
  joint : ∀ I : Word, ContinuousOn (fun z : ℝ × Velocity => partialD I (u z.1) z.2) (U ×ˢ univ)

variable {U : Set ℝ}

theorem Spatial.mono {V : Set ℝ} (h : Spatial U u) (hv : V ⊆ U) : Spatial V u :=
  ⟨fun _ ht => h.regular _ (hv ht),fun I => (h.joint I).mono (prod_mono hv Subset.rfl)⟩

theorem Spatial.continuous (h : Spatial U u) :
    ContinuousOn (Function.uncurry u) (U ×ˢ univ) := h.joint []

theorem Spatial.time (h : Spatial U u) (v : Velocity) : ContinuousOn (fun t => u t v) U :=
  h.continuous.comp (continuous_id.prodMk continuous_const).continuousOn
    (fun _ ht => ⟨ht,mem_univ _⟩)

theorem Spatial.fixed (U : Set ℝ) (hf : ContDiff ℝ ∞ f) : Spatial U (fun _ => f) :=
  ⟨fun _ _ => hf,fun I => ((smooth hf I).continuous.comp continuous_snd).continuousOn⟩

theorem Spatial.tail (h : Spatial U u) (I : Word) :
    Spatial U (fun t => partialD I (u t)) where
  regular t ht := smooth (h.regular t ht) I
  joint J := by simpa only [Ordered.derivative_append] using h.joint (J ++ I)

theorem Spatial.add (h : Spatial U u) (h' : Spatial U b) :
    Spatial U (fun t v => u t v + b t v) where
  regular t ht := (h.regular t ht).add (h'.regular t ht)
  joint I := by
    refine ((h.joint I).add (h'.joint I)).congr ?_
    intro z hz
    exact congrFun (add_word (h.regular z.1 hz.1) (h'.regular z.1 hz.1) I) z.2

theorem word_sum {α : Type*} (s : Finset α) {F : α → Velocity → ℝ}
    (hf : ∀ i, ContDiff ℝ ∞ (F i)) (I : Word) :
    partialD I (fun y => ∑ i ∈ s, F i y) = fun y => ∑ i ∈ s, partialD I (F i) y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    simpa using scale_word (contDiff_const (c := (1:ℝ))) 0 I
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [add_word (hf i) (ContDiff.sum fun j _ => hf j),ih]

theorem Spatial.sum {α : Type*} [Fintype α] {F : α → ℝ → Velocity → ℝ}
    (hf : ∀ i, Spatial U (F i)) : Spatial U (fun t x => ∑ i, F i t x) where
  regular t ht := ContDiff.sum fun i _ => (hf i).regular _ ht
  joint I := by
    refine (continuousOn_finset_sum Finset.univ (fun i _ => (hf i).joint I)).congr ?_
    intro z hz
    exact congrFun (word_sum Finset.univ (F := fun i => F i z.1)
      (fun i => (hf i).regular _ hz.1) I) z.2

end Cut

end Landau

end FengWangKac
