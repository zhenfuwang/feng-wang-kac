import FengWangKac.LandauPieceUnique

/-! # Gluing classical Landau solutions with different horizons -/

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

theorem Piece.congr (hu : Piece u T K) (he : EqOn u b (Icc 0 T)) : Piece b T K := by
  have hi : EqOn (Function.uncurry u) (Function.uncurry b) (Icc 0 T ×ˢ univ) :=
    fun z hz => congrFun (he hz.1) z.2
  refine ⟨hu.time,hu.size,fun t ht => ?_,hu.continuous.congr hi.symm,
    hu.smooth.congr (hi.symm.mono (prod_mono_left Ioo_subset_Icc_self)),
    fun t ht v => ?_,fun t ht => ?_,fun t ht => ?_⟩
  · rw [← he ht]
    exact hu.nonneg t ht
  · rw [← he (Ioo_subset_Icc_self ht)]
    refine (hu.equation t ht v).congr_of_eventuallyEq ?_
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with r hr
    exact congrFun (he hr).symm v
  · rw [← he ht]
    exact hu.upper t ht
  rw [← he (Ioo_subset_Icc_self ht)]
  exact hu.second t ht

theorem Piece.overlap (hu : Piece u T K) (hb : Piece b τ L) (he : u 0 = b 0) :
    EqOn u b (Icc 0 (min T τ)) :=
  (hu.weaken (lt_min hu.time hb.time) (min_le_left _ _) le_rfl).unique
    (hb.weaken (lt_min hu.time hb.time) (min_le_right _ _) le_rfl) he

def Complete (u : ℝ → Velocity → ℝ) : Prop := ∀ T > 0, ∃ K, Piece u T K

theorem glue (h : ∀ T > 0, ∃ u K, u 0 = f ∧ Piece u T K) :
    ∃ u, u 0 = f ∧ Complete u := by
  let S := fun r : ℝ => max r 0 + 1
  have hs (r) : 0 < S r := by unfold S; linarith [le_max_right r (0:ℝ)]
  have ht (r) : r ≤ S r := by unfold S; linarith [le_max_left r (0:ℝ)]
  choose u K he hu using fun r => h (S r) (hs r)
  refine ⟨fun r => u r r,he 0,?_⟩
  intro T hT
  have hh := (hu T).weaken hT (ht T) le_rfl
  refine ⟨K T,hh.congr ?_⟩
  intro r hr
  exact hh.overlap (hu r) ((he T).trans (he r).symm) ⟨hr.1,le_min hr.2 (ht r)⟩

theorem Complete.unique (hu : Complete u) (hb : Complete b) (he : u 0 = b 0) :
    EqOn u b (Ici 0) := by
  intro t ht
  have ht' := mem_Ici.mp ht
  obtain ⟨_,h⟩ := hu (t+1) (by positivity)
  obtain ⟨_,h'⟩ := hb (t+1) (by positivity)
  exact h.unique h' he ⟨ht',(lt_add_one _).le⟩

end Landau

end FengWangKac
