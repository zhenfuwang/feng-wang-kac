import FengWangKac.BoltzmannHSLwResolvent

/-! # Pointwise angular equation without cutoff -/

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

theorem full_modulus (hb : First b) (ht : 0 < t) (hf : Modulus f L) :
    Modulus (fullStep b t f) (4 * L) :=
  modulus_of_rotate _ ((full_resolvent hb).bound ht) ((full_resolvent hb).covariant ht) hf

theorem drift_limit (hb : First b) (ht : 0 < t) (hf : Modulus f L) (e : Direction) :
    Tendsto (fun ε => drift (angleCut b ε) (finite (angleCut b ε) t f) e)
      (𝓝[>] (0:ℝ)) (𝓝 (drift b (fullStep b t f) e)) := by
  refine tendsto_integral_filter_of_dominated_convergence
    (fun σ => b (dot e σ) * arccos (dot e σ) * (4*L)) ?_ ?_
    ((hb.moment e).mul_const _) ?_
  · filter_upwards [eventually_good_cut hb.folded] with ε he
    exact (drift_integrable (hb.cut ε) (finite_modulus he.cutoff ht hf) e).aestronglyMeasurable
  · filter_upwards [eventually_good_cut hb.folded] with ε he
    filter_upwards with σ
    rw [norm_mul,Real.norm_of_nonneg ((angleCut b ε).nonneg _),mul_assoc,mul_comm (arccos _)]
    exact mul_le_mul (angleCut_le _ _ _)
      ((finite_modulus he.cutoff ht hf).angle _ _) (norm_nonneg _) (b.nonneg _)
  filter_upwards with σ
  refine ((fullStep_limit_apply hb ht f e).sub
    (fullStep_limit_apply hb ht f σ) |>.const_mul (b (dot e σ))).congr' ?_
  filter_upwards [eventually_eq hb.folded (dot e σ)] with ε he
  rw [he]

theorem full_equation (hb : First b) (ht : 0 < t) (hf : Modulus f L) (e : Direction) :
    fullStep b t f e + t * drift b (fullStep b t f) e = f e := by
  refine tendsto_nhds_unique_of_eventuallyEq
    ((fullStep_limit_apply hb ht f e).add ((drift_limit hb ht hf e).const_mul t))
    tendsto_const_nhds ?_
  filter_upwards [eventually_good_cut hb.folded] with ε he
  exact finite_equation he.cutoff ht f e

theorem full_unique (hb : First b) (ht : 0 < t) (hg : Modulus g L)
    (he : ∀ e, g e + t * drift b g e = f e) : fullStep b t f = g := by
  have hh : Tendsto (fun ε => shifted (angleCut b ε) t g) (𝓝[>] (0:ℝ)) (𝓝 f) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hl : Tendsto (fun ε => t * (tail b ε * L)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      simpa only [zero_mul,mul_zero] using ((tail_limit hb).mul_const L).const_mul t
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hl
    filter_upwards [eventually_good_cut hb.folded] with ε hh
    rw [ContinuousMap.norm_le _ (mul_nonneg ht.le (mul_nonneg (tail_nonneg _ _) hg.1))]
    intro e
    rw [ContinuousMap.sub_apply,← he e,shifted_apply,ContinuousMap.add_apply,
      ContinuousMap.smul_apply,smul_eq_mul,generator_apply hh.cutoff,add_sub_add_left_eq_sub,
      ← mul_sub,norm_mul,Real.norm_of_nonneg ht.le,norm_sub_rev]
    exact mul_le_mul_of_nonneg_left (drift_tail hb hg ε e) ht.le
  refine tendsto_nhds_unique_of_eventuallyEq
    (fullStep_limit_of_tendsto hb ht hh) tendsto_const_nhds ?_
  filter_upwards [eventually_good_cut hb.folded] with ε he
  exact finite_shifted he.cutoff ht g

end ParticleFI
end FengWangKac.Boltzmann
