import FengWangKac.LandauWalkStability

/-! # Compactly supported profiles and global jet bounds -/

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
namespace Walk

variable {W : Field} {F G : Params → ℝ} {θ : Params}

def Supported (f : Velocity → ℝ) (R : ℝ) : Prop := ∀ x, R < ‖x‖ → f x = 0

theorem Supported.word (he : Supported f R) (I : Word) : Supported (partialD I f) R := by
  intro x hx
  have ht : f =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hx)] with y hy
    exact he y hy
  rw [(local_word ht I).eq_of_nhds]
  simpa using congrFun (scale_word (contDiff_const (c := (1:ℝ))) 0 I) x

theorem Supported.zero (he : Supported f R) (hx : R < ‖x‖) (n : ℕ) :
    bundle n f x = 0 := by
  ext i
  exact he.word i.val x hx

theorem Supported.bound (he : Supported f R) (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ x, ‖bundle n f x‖ ≤ M := by
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0:Velocity) R).exists_bound_of_continuousOn
    (bundle_smooth hf n).continuous.continuousOn
  refine ⟨max 1 M,by positivity,fun x => ?_⟩
  rcases le_or_gt ‖x‖ R with hx|hx
  · exact (hM x (by simpa using hx)).trans (le_max_right _ _)
  rw [he.zero hx,norm_zero]
  exact (zero_le_one.trans (le_max_left _ _))

theorem Supported.center (he : Supported f R) (hW : Stationary W R) (r : ℝ) (w : Velocity) :
    Supported (centered W f r w) R :=
  fun x hx => (fixed hW hx f r w).trans (he x hx)

theorem bundle_base (f : Velocity → ℝ) (x : Velocity) : ‖bundle 0 f x‖ = |f x| := by
  have h : ∀ I : Index 0, I = ⟨[],by simp⟩ := by
    intro I
    exact Subtype.ext (List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero I.property))
  rw [EuclideanSpace.norm_eq,Finset.sum_eq_single_of_mem (⟨[],by simp⟩ : Index 0)
    (Finset.mem_univ _) (fun i _ hi => (hi (h i)).elim),Real.sqrt_sq (norm_nonneg _)]
  exact Real.norm_eq_abs _

end Walk

end Landau

end FengWangKac
