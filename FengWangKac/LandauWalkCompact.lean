import FengWangKac.LandauWalkPullback

/-! # Uniform control of the pullback coefficients on bounded sets -/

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

def box (R : ℝ) := closedBall (0:Params) (max 1 R)

theorem box_mem (hr : |r| ≤ 1) (hw : ‖w‖ ≤ R) (hx : ‖x‖ ≤ R) : (r,w,x) ∈ box R := by
  rw [box,mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,Prod.norm_def]
  exact max_le_max hr (max_le hw hx)

theorem compact_control {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Params → E} (ha : ContDiff ℝ ∞ A) (R : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ r w x, |r| ≤ 1 → ‖w‖ ≤ R → ‖x‖ ≤ R →
      ‖A (r,w,x)‖ ≤ C ∧ ‖A (r,w,x) - A (-r,w,x)‖ ≤ C * (2*|r|) := by
  have hc : IsCompact (box R) := isCompact_closedBall _ _
  obtain ⟨b,hb⟩ := hc.exists_bound_of_continuousOn ha.continuous.continuousOn
  obtain ⟨d,hd⟩ := hc.exists_bound_of_continuousOn
    (ha.fderiv_right (m := ∞) (by simp)).continuous.continuousOn
  refine ⟨max 1 (max b d),by positivity,?_⟩
  intro r w x hr hw hx
  have hp := box_mem hr hw hx
  have hn := box_mem (r := -r) (by rwa [abs_neg]) hw hx
  refine ⟨(hb _ hp).trans ((le_max_left _ _).trans (le_max_right _ _)),?_⟩
  have he : ‖(r,w,x) - ((-r,w,x) : Params)‖ = 2*|r| := by
    simp [Prod.norm_def,sub_neg_eq_add,← two_mul]
  rw [← he]
  exact (convex_closedBall (0:Params) (max 1 R)).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => ha.differentiable (by simp) y)
    (fun y hy => (hd y hy).trans ((le_max_right _ _).trans (le_max_right _ _))) hn hp

end Walk

end Landau

end FengWangKac
