import FengWangKac.LandauWalkIntegral

/-! # Pass the averaged diffusion and the time increment to the limit -/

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

theorem generator_limit (𝓜 : Model R) (hs : ∀ n, Data R B (seq n))
    (hk : ∀ n, Bounds 2 (seq n) K) (hf : ContDiff ℝ ∞ f)
    (ht : ∀ I x, Tendsto (fun n => partialD I (seq n) x) atTop (𝓝 (partialD I f x)))
    (x : Velocity) : Tendsto (fun n => generator 𝓜 (seq n) x) atTop (𝓝 (generator 𝓜 f x)) := by
  obtain ⟨L,hL,hl⟩ := 𝓜.bound
  have he (i) : Tendsto (fun n => mean 𝓜.law (test (𝓜.field i) (seq n)) x) atTop
      (𝓝 (mean 𝓜.law (test (𝓜.field i) f) x)) := by
    unfold mean
    refine tendsto_integral_of_dominated_convergence (fun _ => B*secondCost K L/2)
      (fun n => (test_cont (𝓜.regular i) (hs n).smooth x).aestronglyMeasurable)
      (integrable_const _) ?_ ?_
    · intro n
      filter_upwards [𝓜.law.bound] with w hw
      rw [Real.norm_eq_abs,test,abs_div,abs_mul,abs_of_pos (by norm_num : 0 < (2:ℝ))]
      exact div_le_div_of_nonneg_right (mul_le_mul ((hs n).bound w)
        (second_bound (hs n).smooth (hk n) (hl i w hw x) x) (abs_nonneg _)
        ((hs n).nonneg w |>.trans ((hs n).range w).2)) (by norm_num)
    filter_upwards with w
    simp_rw [fun n => test_form (hs n).smooth,test_form hf]
    exact tendsto_finset_sum _ fun j _ => tendsto_finset_sum _ fun k _ =>
      ((((ht [] w).mul_const _).mul_const _).div_const _).mul (ht [k,j] x)
  exact (Tendsto.const_mul _ (tendsto_finset_sum _ (fun i _ => he i))).add
    (((ht [] x).mul (ht [] x)).const_mul _)

theorem Limit.speed_limit (Z : Limit 𝓜 B T f) (ht : t ∈ Icc 0 T) (x : Velocity) :
    Tendsto (fun n => (Z.p n).speed x t) atTop (𝓝 (generator 𝓜 (Z.u t) x)) := by
  obtain ⟨K,_,hk⟩ := uniform_bounds 𝓜 Z.start 2
  obtain ⟨C,_,hc⟩ := mesh_error 𝓜 Z.start
  have he := generator_limit 𝓜 (seq := fun n => (Z.p n).curve t)
    (fun n => (Z.p n).capped ((Z.p n).index_le t))
    (fun n => hk _ _ ((Z.p n).index_le t)) (Z.regular ht) (Z.words ht) x
  apply he.congr_dist
  have hd := Z.fine.sqrt.const_mul C
  rw [Real.sqrt_zero,mul_zero] at hd
  refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_) hd
  rw [dist_comm,Real.dist_eq]
  exact hc _ _ ((Z.p n).index_le t) x

end Walk

end Landau

end FengWangKac
