import FengWangKac.BoltzmannHSLwAverage

/-! # Smooth families of continuous angular functions in the uniform norm -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace ParticleFI

open MeasureTheory
open scoped ContDiff ENNReal

variable {n : ℕ} {i j : Fin n} {V W : Configuration n} {p : Pair} {σ e d : Direction}
variable {F G H : Configuration n → ℝ} {x y z : State n} {C : Set (State n)}
variable {b : Angular} {γ ε δ Λ c h s t a r M K L : ℝ}

variable {τ u ν₀ l D : ℝ} {β : ℝ → ℝ}
variable {f g q : C(Direction, ℝ)} {R : Orthogonal}

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {Φ : X × Velocity → Y} {Λ₁ : X × Velocity → X →L[ℝ] Y}

/-- A continuous parameterized family of linear maps can be evaluated on one vector. -/
def inside (X Y : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    C(Direction, X →L[ℝ] Y) →L[ℝ] X →L[ℝ] C(Direction, Y) :=
  let T (F : C(Direction, X →L[ℝ] Y)) : X →L[ℝ] C(Direction, Y) :=
    LinearMap.mkContinuous
      { toFun := fun x => ⟨fun d => F d x,F.continuous.clm_apply continuous_const⟩
        map_add' := fun x y => ContinuousMap.ext fun d => map_add (F d) x y
        map_smul' := fun k x => ContinuousMap.ext fun d => map_smul (F d) k x }
      ‖F‖ (by
        intro x
        apply (ContinuousMap.norm_le _ (by positivity)).mpr
        intro d
        exact ((F d).le_opNorm x).trans
          (mul_le_mul_of_nonneg_right (F.norm_coe_le_norm d) (norm_nonneg _)))
  LinearMap.mkContinuous
    { toFun := T
      map_add' := fun F G => ContinuousLinearMap.ext fun _ => ContinuousMap.ext fun _ => rfl
      map_smul' := fun k F => ContinuousLinearMap.ext fun _ => ContinuousMap.ext fun _ => rfl }
    1 (by
      intro F
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg F) fun x => ?_
      apply (ContinuousMap.norm_le _ (by positivity)).mpr
      intro d
      exact ((F d).le_opNorm x).trans
        (mul_le_mul_of_nonneg_right (F.norm_coe_le_norm d) (norm_nonneg _)))

def restrictSphere (hΦ : Continuous Φ) : C(X, C(Direction, Y)) :=
  ContinuousMap.curry ⟨fun p => Φ (p.1,p.2),hΦ.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))⟩

/-- Differentiability under restriction to a compact angular variable. -/
theorem restrict_derivative (hΦ : Continuous Φ) (hΛ : Continuous Λ₁)
    (hd : ∀ x : X, ∀ d : Direction,
      HasFDerivAt (fun y => Φ (y,d)) (Λ₁ (x,d)) x) (x₀ : X) :
    HasFDerivAt (restrictSphere hΦ) (inside X Y (restrictSphere hΛ x₀)) x₀ := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  intro ε he
  obtain ⟨δ,hδ,hg⟩ := Metric.continuousAt_iff.mp
    ((restrictSphere hΛ).continuous.continuousAt (x := x₀)) ε he
  filter_upwards [Metric.ball_mem_nhds (0:X) hδ] with h hh
  apply (ContinuousMap.norm_le _ (mul_nonneg he.le (norm_nonneg _))).mpr
  intro d
  have hy : x₀+h ∈ Metric.ball x₀ δ := by
    simpa [Metric.mem_ball,dist_eq_norm] using hh
  have hr := (convex_ball x₀ δ).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f := fun y => Φ (y,d)) (f' := fun y => Λ₁ (y,d)) (φ := Λ₁ (x₀,d))
    (fun y _ => (hd y d).hasFDerivWithinAt)
    (fun y hy => show ‖Λ₁ (y,d) - Λ₁ (x₀,d)‖ ≤ ε from
      ((restrictSphere hΛ y - restrictSphere hΛ x₀).norm_coe_le_norm d).trans
        (by rw [← dist_eq_norm]; exact (hg hy).le))
    (Metric.mem_ball_self hδ) hy
  rw [add_sub_cancel_left] at hr
  exact hr

end ParticleFI
end FengWangKac.Boltzmann
