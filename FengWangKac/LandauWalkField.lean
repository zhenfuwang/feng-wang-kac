import FengWangKac.LandauWalkRemainder

/-! # Uniform field bounds and the spatial form of the jump generator -/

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
variable {μ : Measure Velocity} {g₀ g₁ : Velocity → Velocity → ℝ}
variable {𝓜 : Model R}

theorem field_bound (hW : ContDiff ℝ ∞ W) (he : Stationary W R) :
    ∃ L : ℝ, 0 < L ∧ ∀ w, ‖w‖ ≤ R → ∀ x, ‖W (w,x)‖ ≤ L := by
  obtain ⟨L,hl⟩ := ((isCompact_closedBall (0:Velocity) R).prod
    (isCompact_closedBall (0:Velocity) R)).exists_bound_of_continuousOn hW.continuous.continuousOn
  refine ⟨max 1 L,by positivity,?_⟩
  intro w hw x
  rcases le_or_gt ‖x‖ R with hx|hx
  · exact (hl (w,x) ⟨by simpa using hw,by simpa using hx⟩).trans (le_max_right _ _)
  simp only [he w x hx,norm_zero]
  positivity

theorem Model.bound (𝓜 : Model R) :
    ∃ L : ℝ, 0 < L ∧ ∀ i w, ‖w‖ ≤ R → ∀ x, ‖𝓜.field i (w,x)‖ ≤ L := by
  choose c hc h using fun i => field_bound (𝓜.regular i) (𝓜.stationary i)
  exact ⟨∑ i, c i,Finset.sum_pos (fun i _ => hc i) Finset.univ_nonempty,
    fun i w hw x => (h i w hw x).trans
      (Finset.single_le_sum (f := c) (fun j _ => (hc j).le) (Finset.mem_univ i))⟩

theorem directional_form (hf : ContDiff ℝ ∞ f) (v x : Velocity) :
    D v (D v f) x = ∑ i, v i * ∑ j, v j * partialD [j,i] f x := by
  rw [D,Sharp.Common.expansion]
  refine Finset.sum_congr rfl fun i _ => congrArg (v i * ·) ?_
  change D (basis i) (D v f) x = _
  rw [D_comm hf.contDiffAt,D,Sharp.Common.expansion]
  rfl

theorem test_form (hf : ContDiff ℝ ∞ f) (W : Field) (w x : Velocity) :
    test W f w x = ∑ i, ∑ j, (f w * W (w,x) i * W (w,x) j / 2) * partialD [j,i] f x := by
  rw [test,directional_form hf]
  simp only [Finset.mul_sum,Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

end Walk

end Landau

end FengWangKac
