import FengWangKac.BoltzmannHSLwCauchy

/-! # Positive covariant angular resolvents and the resolvent identity -/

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

/-- Properties shared by the bounded and limiting angular resolvents. -/
structure Resolvent (P : ℝ → SphereOperator) : Prop where
  bound : ∀ {t}, 0 < t → ∀ f, ‖P t f‖ ≤ ‖f‖
  positivity : ∀ {t}, 0 < t → ∀ f, (∀ e, 0 ≤ f e) → ∀ d, 0 ≤ P t f d
  covariant : ∀ {t}, 0 < t → ∀ f R, P t (rotate R f) = rotate R (P t f)
  identity : ∀ {s t}, 0 < s → 0 < t → ∀ f,
    P s (f + ((s-t)/t) • (f - P t f)) = P t f

theorem finite_resolvent (hb : b.Cutoff) : Resolvent (finite b) where
  bound ht := finite_bound hb ht
  positivity ht _ hf := finite_nonneg hb ht hf
  covariant ht := finite_rotate hb ht
  identity {s t} hs ht f := by
    let g := finite b t f
    have hg : f = g + t • generator b g := by
      rw [← shifted_apply,shifted_finite hb ht]
    have he : f + ((s-t)/t) • (f - g) = shifted b s g := by
      rw [hg,add_sub_cancel_left,smul_smul,div_mul_cancel₀ _ ht.ne',shifted_apply]
      module
    exact (congrArg (finite b s) he).trans (finite_shifted hb hs g)

private theorem solve_linear (hb : First b) (ht : 0 < t) :
    ∃ A : SphereOperator, ∀ f, A f = solve b t f := by
  refine ⟨LinearMap.mkContinuous
    { toFun := solve b t
      map_add' := fun f g => tendsto_nhds_unique (solve_limit hb ht (f+g))
        (((solve_limit hb ht f).add (solve_limit hb ht g)).congr'
          (Eventually.of_forall fun ε => (map_add _ f g).symm))
      map_smul' := fun k f => tendsto_nhds_unique (solve_limit hb ht (k • f))
        (((solve_limit hb ht f).const_smul k).congr'
          (Eventually.of_forall fun ε => (map_smul _ k f).symm)) }
    1 (by
      intro f
      rw [one_mul]
      refine le_of_tendsto (solve_limit hb ht f).norm ?_
      filter_upwards [eventually_good_cut hb.folded] with ε he
      exact finite_bound he.cutoff ht f),fun _ => rfl⟩

open scoped Classical in
def fullStep (b : Angular) (t : ℝ) : SphereOperator :=
  if h : First b ∧ 0 < t then (solve_linear h.1 h.2).choose else 0

theorem fullStep_limit (hb : First b) (ht : 0 < t) (f : SphereFunction) :
    Tendsto (fun ε => finite (angleCut b ε) t f) (𝓝[>] (0:ℝ)) (𝓝 (fullStep b t f)) := by
  rw [fullStep,dif_pos (show First b ∧ 0 < t from ⟨hb,ht⟩),(solve_linear hb ht).choose_spec f]
  exact solve_limit hb ht f

theorem fullStep_limit_apply (hb : First b) (ht : 0 < t) (f : SphereFunction) (e : Direction) :
    Tendsto (fun ε => finite (angleCut b ε) t f e) (𝓝[>] (0:ℝ)) (𝓝 (fullStep b t f e)) :=
  ((continuous_eval_const e).tendsto _).comp (fullStep_limit hb ht f)

theorem fullStep_limit_of_tendsto (hb : First b) (ht : 0 < t) {g : ℝ → SphereFunction}
    (hg : Tendsto g (𝓝[>] (0:ℝ)) (𝓝 f)) :
    Tendsto (fun ε => finite (angleCut b ε) t (g ε)) (𝓝[>] (0:ℝ)) (𝓝 (fullStep b t f)) := by
  refine Metric.tendsto_nhds.mpr fun r hr => ?_
  filter_upwards [eventually_good_cut hb.folded,Metric.tendsto_nhds.mp hg _ (half_pos hr),
    Metric.tendsto_nhds.mp (fullStep_limit hb ht f) _ (half_pos hr)] with ε he h₁ h₂
  refine lt_of_le_of_lt (dist_triangle _ (finite (angleCut b ε) t f) _) ?_
  rw [← add_halves r]
  refine add_lt_add ?_ h₂
  rw [dist_eq_norm,← map_sub]
  rw [dist_eq_norm] at h₁
  exact (finite_bound he.cutoff ht _).trans_lt h₁

theorem full_resolvent (hb : First b) : Resolvent (fullStep b) where
  bound ht f := by
    refine le_of_tendsto (fullStep_limit hb ht f).norm ?_
    filter_upwards [eventually_good_cut hb.folded] with ε he
    exact finite_bound he.cutoff ht f
  positivity ht f hf d := by
    refine ge_of_tendsto (fullStep_limit_apply hb ht f d) ?_
    filter_upwards [eventually_good_cut hb.folded] with ε he
    exact finite_nonneg he.cutoff ht hf d
  covariant ht f R := by
    ext e
    refine tendsto_nhds_unique_of_eventuallyEq
      (fullStep_limit_apply hb ht (rotate R f) e)
      (fullStep_limit_apply hb ht f (turn R e)) ?_
    filter_upwards [eventually_good_cut hb.folded] with ε he
    rw [finite_rotate he.cutoff ht,rotate_apply]
  identity {s t} hs ht f := by
    refine tendsto_nhds_unique_of_eventuallyEq
      (fullStep_limit_of_tendsto hb hs (tendsto_const_nhds.add
        ((tendsto_const_nhds.sub (fullStep_limit hb ht f)).const_smul ((s-t)/t))))
      (fullStep_limit hb ht f) ?_
    filter_upwards [eventually_good_cut hb.folded] with ε he
    exact (finite_resolvent he.cutoff).identity hs ht f

end ParticleFI
end FengWangKac.Boltzmann
