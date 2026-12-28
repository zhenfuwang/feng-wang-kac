import FengWangKac.LandauBootstrapSmooth
import FengWangKac.LandauPieceTrajectory

/-! # A classical solution up to an arbitrary prescribed density threshold -/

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

namespace Extraction
open Family
variable (Z : Extraction a B T f)

theorem smooth : ContDiffOn ℝ ∞ (Function.uncurry Z.u) (Ioo 0 Z.τ ×ˢ univ) := by
  intro z hz
  have hm : z ∈ Ioo (z.1/2) Z.τ ×ˢ univ := ⟨⟨half_lt_self hz.1.1,hz.1.2⟩,hz.2⟩
  exact ((Bootstrap.interior Z (half_pos hz.1.1)).contDiffAt
    ((isOpen_Ioo.prod isOpen_univ).mem_nhds hm)).contDiffWithinAt

theorem piece : Piece Z.u Z.τ Z.K :=
  ⟨Z.positive,Z.uniform.size,fun t _ x => (Z.range t x).1,
    Z.continuous.continuousOn,Z.smooth,fun _ ht => Z.equation ht,
    fun t _ x => (le_abs_self _).trans (Z.tail t x),
    fun _ ht i j x => (Z.second (Ioo_subset_Ioc_self ht)).weaken le_rfl
      (by decide : 2 ≤ 4) [i,j] le_rfl x⟩

end Extraction

theorem stopped (hf : InitialDensity a f) (hb : a.L₀ < B) (ht : 0 < T) :
    ∃ τ ∈ Ioc 0 T, ∃ u K, u 0 = f ∧ Piece u τ K ∧
      (∀ t ∈ Icc 0 τ, ∀ x, u t x ≤ B) ∧ (τ < T → ∃ x, u τ x = B) := by
  obtain ⟨Z⟩ := extract (admissible hf) hb ht
  refine ⟨Z.τ,⟨Z.positive,Z.horizon.2⟩,Z.u,Z.K,Z.initial,Z.piece,fun t _ x => (Z.range t x).2,?_⟩
  intro h
  obtain ⟨x,_,hx⟩ := Z.hit h
  exact ⟨x,hx⟩

end Cut

end Landau

end FengWangKac
