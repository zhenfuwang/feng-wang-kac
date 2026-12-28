import FengWangKac.LandauWalkCluster

/-! # Pointwise convergence and local jet bounds imply convergence of all derivatives -/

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
variable {seq : ℕ → Velocity → ℝ} {φ : ℕ → ℕ} {Z : Limit 𝓜 B T f}

theorem Controlled.gradient_limit (h : Controlled seq)
    (ht : ∀ y, Tendsto (fun n => seq n y) atTop (𝓝 (f y))) (x : Velocity) :
    Tendsto (fun n => gradient (seq n) x) atTop (𝓝 (gradient f x)) := by
  refine tendsto_of_subseq_tendsto fun φ hφ => ?_
  obtain ⟨v,hv,ι,hi⟩ := h.cluster ht x hφ
  rw [gradient,hv.fderiv,LinearIsometryEquiv.symm_apply_apply]
  exact ⟨ι,hi⟩

theorem Controlled.word_limit (h : Controlled seq)
    (ht : ∀ y, Tendsto (fun n => seq n y) atTop (𝓝 (f y))) (I : Word) (x : Velocity) :
    Tendsto (fun n => partialD I (seq n) x) atTop (𝓝 (partialD I f x)) := by
  induction I generalizing x with
  | nil => exact ht _
  | cons i I ih =>
    have he := ((h.tail I).gradient_limit ih x).inner (𝕜 := ℝ)
      (tendsto_const_nhds (x := basis i))
    simpa only [gradient_inner,cons] using he

theorem Controlled.smooth_limit (h : Controlled seq)
    (ht : ∀ y, Tendsto (fun n => seq n y) atTop (𝓝 (f y))) : ContDiff ℝ ∞ f := by
  refine smooth_of_words fun I x => ?_
  obtain ⟨_,he,_⟩ := (h.tail I).cluster (h.word_limit ht I) x tendsto_id
  exact he.differentiableAt

theorem Controlled.moving (h : Controlled seq)
    (ht : ∀ y, Tendsto (fun n => seq n y) atTop (𝓝 (f y))) (I : Word)
    {y : ℕ → Velocity} (hy : Tendsto y atTop (𝓝 x)) :
    Tendsto (fun n => partialD I (seq n) (y n)) atTop (𝓝 (partialD I f x)) := by
  obtain ⟨K,hK,hk⟩ := (h.tail I).bounds 1 x
  apply (h.word_limit ht I x).congr_dist
  have hd := (hy.sub_const x).norm.const_mul (3*K)
  rw [sub_self,norm_zero,mul_zero] at hd
  refine squeeze_zero' (Eventually.of_forall fun n => dist_nonneg) ?_ hd
  filter_upwards [hk,hy.eventually (closedBall_mem_nhds x zero_lt_one)] with n hn hnx
  rw [dist_comm,dist_eq_norm]
  exact (convex_closedBall x 1).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (smooth (h.regular n) I).differentiable (by simp) z)
    (fun z hz => Sharp.Common.operator_bound hK.le (fun i => hn [i] (by simp) z hz))
    (mem_closedBall_self zero_le_one) hnx

end Walk

end Landau

end FengWangKac
