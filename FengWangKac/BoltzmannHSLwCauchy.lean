import FengWangKac.BoltzmannHSLwTail
import FengWangKac.BoltzmannHSLwApprox

/-! # Strong convergence of the angular resolvents -/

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

theorem shifted_difference (hb : First b) (he : GoodCut b ε) (hd : GoodCut b δ)
    (ht : 0 < τ) (hf : Modulus f L) :
    ‖shifted (angleCut b ε) τ f - shifted (angleCut b δ) τ f‖ ≤
      τ * ((tail b ε + tail b δ) * L) := by
  have hn := mul_nonneg ht.le (mul_nonneg (add_nonneg
    (tail_nonneg b ε) (tail_nonneg b δ)) hf.1)
  apply (ContinuousMap.norm_le _ hn).mpr
  intro e
  simp only [shifted_apply,ContinuousMap.sub_apply,
    ContinuousMap.smul_apply,smul_eq_mul,generator_apply he.cutoff,generator_apply hd.cutoff,
    add_sub_add_left_eq_sub,← mul_sub,norm_mul,Real.norm_of_nonneg ht.le]
  apply mul_le_mul_of_nonneg_left _ ht.le
  rw [add_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (drift b f e) _).trans ?_
  rw [norm_sub_rev _ (drift b f e)]
  exact add_le_add (drift_tail hb hf ε e) (drift_tail hb hf δ e)

theorem finite_difference (hb : First b) (he : GoodCut b ε) (hd : GoodCut b δ)
    (ht : 0 < τ) (hf : Modulus f L) :
    ‖finite (angleCut b ε) τ f - finite (angleCut b δ) τ f‖ ≤
      τ * ((tail b ε + tail b δ) * (4*L)) := by
  refine (shifted_bound he.cutoff ht _).trans ?_
  rw [map_sub,shifted_finite he.cutoff ht,norm_sub_rev]
  have h := shifted_difference hb he hd ht (finite_modulus hd.cutoff ht hf)
  rw [shifted_finite hd.cutoff ht] at h
  exact h

theorem finite_cauchy (hb : First b) (ht : 0 < τ) (f : SphereFunction) :
    Cauchy (map (fun ε => finite (angleCut b ε) τ f) (𝓝[>] (0:ℝ))) := by
  refine Metric.cauchy_iff.mpr ⟨inferInstance,fun r hr => ?_⟩
  have h₀ : 0 < r/5 := by positivity
  obtain ⟨g,L,hg,hfg⟩ := approximate f h₀
  let A ε := τ * (tail b ε * (4*L))
  have ha : Tendsto A (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [zero_mul,mul_zero] using ((tail_limit hb).mul_const (4*L)).const_mul τ
  let S := {ε | GoodCut b ε ∧ A ε < r/5}
  have hs : S ∈ 𝓝[>] (0:ℝ) := (eventually_good_cut hb.folded).and (ha.eventually (gt_mem_nhds h₀))
  refine ⟨_ '' S,image_mem_map hs,?_⟩
  rintro _ ⟨ε,⟨he,he'⟩,rfl⟩ _ ⟨δ,⟨hd,hd'⟩,rfl⟩
  rw [dist_eq_norm]
  have hn (ξ) (hh : GoodCut b ξ) :
      ‖finite (angleCut b ξ) τ f - finite (angleCut b ξ) τ g‖ ≤ r/5 := by
    rw [← map_sub]
    exact (finite_bound hh.cutoff ht _).trans hfg
  refine lt_of_le_of_lt (norm_sub_le_norm_sub_add_norm_sub _
    (finite (angleCut b ε) τ g) _) ?_
  refine lt_of_le_of_lt (add_le_add (hn _ he)
    (norm_sub_le_norm_sub_add_norm_sub _ (finite (angleCut b δ) τ g) _)) ?_
  rw [norm_sub_rev (finite (angleCut b δ) τ g)]
  unfold A at he' hd'
  linarith only [he',hd',finite_difference hb he hd ht hg,hn _ hd,hr]

def solve (b : Angular) (τ : ℝ) (f : SphereFunction) : SphereFunction :=
  limUnder (𝓝[>] (0:ℝ)) fun ε => finite (angleCut b ε) τ f

theorem solve_limit (hb : First b) (ht : 0 < τ) (f : SphereFunction) :
    Tendsto (fun ε => finite (angleCut b ε) τ f) (𝓝[>] (0:ℝ)) (𝓝 (solve b τ f)) :=
  tendsto_nhds_limUnder (cauchy_map_iff_exists_tendsto.mp (finite_cauchy hb ht f))

end ParticleFI
end FengWangKac.Boltzmann
