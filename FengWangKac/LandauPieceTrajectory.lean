import FengWangKac.LandauPieceGluing
import FengWangKac.OriginalPaper

/-! # Passage from finite pieces to the continuum hypotheses of the two main theorems -/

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

theorem Piece.norms (hu : Piece u T K) : ∃ B : ℝ, ∀ t ∈ Icc 0 T,
    Integrable (u t) ∧ (∫ v, u t v) ≤ B ∧ ∀ v, u t v ≤ B := by
  refine ⟨max K (K * ∫ v, weight 2 v),?_⟩
  intro t ht
  have hi := (hu.envelope ht).integrable (hu.slice ht)
  refine ⟨hi,le_trans ?_ (le_max_right _ _),fun v =>
    ((le_abs_self _).trans ((hu.envelope ht).cap v)).trans (le_max_left _ _)⟩
  rw [← integral_const_mul]
  exact integral_mono hi ((weight_int le_rfl).const_mul K)
    (fun v => (le_abs_self _).trans (hu.bound ht v))

namespace Complete

variable (hu : Complete u)
include hu

theorem nonneg (t : ℝ) (ht : 0 ≤ t) (v : Velocity) : 0 ≤ u t v := by
  obtain ⟨_,h⟩ := hu (t+1) (by positivity)
  exact h.nonneg t ⟨ht,(lt_add_one _).le⟩ v

theorem joint : ContinuousOn (Function.uncurry u) (Ici 0 ×ˢ univ) := by
  intro z hz
  have ht : 0 ≤ z.1 := hz.1
  obtain ⟨_,h⟩ := hu (z.1+1) (by positivity)
  refine (h.continuous z ⟨⟨ht,(lt_add_one _).le⟩,mem_univ _⟩).mono_of_mem_nhdsWithin ?_
  have he : ∀ᶠ y : ℝ × Velocity in 𝓝 z, y.1 < z.1 + 1 :=
    continuous_fst.continuousAt.eventually (gt_mem_nhds (lt_add_one z.1))
  filter_upwards [self_mem_nhdsWithin,he.filter_mono nhdsWithin_le_nhds] with y hy ht'
  exact ⟨⟨hy.1,ht'.le⟩,mem_univ _⟩

theorem smooth : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ) := by
  intro z hz
  have ht : 0 < z.1 := hz.1
  obtain ⟨_,h⟩ := hu (z.1+1) (by positivity)
  exact (h.smooth.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds
    (show z ∈ Ioo 0 (z.1+1) ×ˢ univ from ⟨⟨ht,lt_add_one _⟩,mem_univ _⟩))).contDiffWithinAt

theorem equation (t : ℝ) (ht : 0 < t) (v : Velocity) :
    deriv (fun s => u s v) t = landauContraction (u t) (u t) v + 8 * π * u t v ^ 2 := by
  obtain ⟨_,h⟩ := hu (t+1) (by positivity)
  exact (h.equation t ⟨ht,lt_add_one _⟩ v).deriv

theorem norms : LocallyBoundedLandau u := by
  intro T hT
  obtain ⟨_,h⟩ := hu T hT
  obtain ⟨B,hB⟩ := h.norms
  exact ⟨B,fun t ht he => hB t ⟨ht.le,he⟩⟩

theorem trajectory : IsLandauSolution u :=
  IsLandauSolution.of_local_norms hu.nonneg hu.joint hu.smooth hu.norms hu.equation

theorem mass_fisher (hi : InitialDensity a (u 0)) :
    (∀ t, 0 ≤ t → (∫ v, u t v) = 1) ∧ LocallyBoundedFisher u := by
  obtain ⟨_,h⟩ := hu.trajectory.exists_frame
  obtain ⟨hm,hI⟩ := (h.local_norms_iff_mass_fisher hi hu.smooth).mp hu.norms
  exact ⟨hm,.of_bound (I := a.I₀) (fun t ht => hI t ht.le)⟩

end Complete

end Landau

end FengWangKac
