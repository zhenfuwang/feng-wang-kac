import FengWangKac.LandauStageHorizon

/-! # Construction of the global classical Coulomb Landau solution -/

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

/-- The target horizon is arbitrary. The approximations use a stopping
level determined by the initial data and that horizon. -/
theorem Admissible.exists_piece (hf : Admissible a f) (ht : 0 < T) :
    ∃ u K, u 0 = f ∧ Piece u T K := by
  obtain ⟨B,hB,h⟩ := Stage.no_early_stop a f ht
  obtain ⟨Z⟩ := Cut.extract hf hB ht
  exact ⟨Z.u,Z.K,Z.initial,(congrArg (fun r => Piece Z.u r Z.K) (h Z)).mp Z.piece⟩

theorem Admissible.exists_complete (hf : Admissible a f) : ∃ u, u 0 = f ∧ Complete u :=
  glue (fun _ ht => hf.exists_piece ht)

theorem exists_piece (hf : InitialDensity a f) (ht : 0 < T) :
    ∃ u K, u 0 = f ∧ Piece u T K :=
  (admissible hf).exists_piece ht

theorem exists_complete (hf : InitialDensity a f) : ∃ u, u 0 = f ∧ Complete u :=
  glue (fun _ ht => exists_piece hf ht)

/-- Uniqueness is on nonnegative times, the domain of the Cauchy problem. -/
theorem global_solution (hf : InitialDensity a f) :
    ∃ u, u 0 = f ∧ Complete u ∧ IsLandauSolution u ∧
      ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ) ∧
      (∀ t, 0 ≤ t → (∫ v, u t v) = 1) ∧ LocallyBoundedFisher u ∧
      ∀ b, b 0 = f → Complete b → EqOn u b (Ici 0) := by
  obtain ⟨u,he,hu⟩ := exists_complete hf
  obtain ⟨hm,hI⟩ := hu.mass_fisher (show InitialDensity a (u 0) by rwa [he])
  exact ⟨u,he,hu,hu.trajectory,hu.smooth,hm,hI,fun b hb hc => hu.unique hc (he.trans hb.symm)⟩

end Landau

end FengWangKac
