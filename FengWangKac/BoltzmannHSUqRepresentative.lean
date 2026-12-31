import FengWangKac.BoltzmannHSUoUniform
import FengWangKac.BoltzmannHSUgGlobal
import FengWangKac.BoltzmannHSLpBounded

/-! # Canonical measurable representatives of regular approximations -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Partial.Smoothing
open Appendix Appendix.ClassicalUpgrade Appendix.ClassicalUpgrade.HigherOrder
open Appendix.ClassicalUpgrade.HigherOrder.Spacetime
open Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {v w x y z ξ η ξ' η' : Velocity} {f g : Velocity → ℝ}
variable {u : ℝ → Velocity → ℝ} {H J : ℝ → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ} {b : Angular} {X : Spin}
variable {p q p' q' : ℝ}

variable {h α μ σ : ℝ}

open Decay
open Third
variable {n k j i : ℕ} {d : ℕ} {X₀ : Frame} {u₀ : Velocity}
variable {xs ys zs : List Velocity}

variable {u' w₁ w₂ : ℝ → Velocity → ℝ} {f₁ f₂ g₁ g₂ : Velocity → ℝ}
variable {L₁ L₂ M₁ M₂ : ℝ} {I : Set ℝ}
variable {φ : ℕ → ℕ} {S : Viscosity.Scheme b γ f}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ}
theorem canonical (S : Scheme b γ f) (φ : ℕ → ℕ) (ht : 0 ≤ t)
    (he : Tendsto (fun n => S.path (φ n) t v) atTop (𝓝 r)) :
    S.representative φ t v = r := by
  have hl : Tendsto (fun n : ℕ => freeze (S.path (φ n)) n t v) atTop (𝓝 r) := by
    refine he.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop t)] with n hn
    rw [freeze_eq _ ⟨ht,hn⟩]
  have hn := ge_of_tendsto' he (fun n => ((S.positive (φ n) ht).pos v).le)
  rw [Scheme.representative,hl.liminf_eq,max_eq_right hn]

theorem canonical_eq (h : S.Limit φ u) (ht : 0 ≤ t) :
    S.representative φ t =ᵐ[volume] u t :=
  (h.pointwise t ht).mono fun _ hv => canonical S φ ht hv

theorem canonical_limit (h : S.Limit φ u) : S.Limit φ (S.representative φ) := by
  refine ⟨h.strict,S.initial_rep φ,S.measurable_rep φ,?_,?_,?_⟩
  · intro t ht
    have he := canonical_eq h ht
    exact ⟨S.measurable_rep_slice φ t,S.nonneg_rep φ t,
      (h.density _ ht).integrable.congr he.symm,(integral_congr_ae he).trans (h.density _ ht).mass⟩
  · intro t ht
    filter_upwards [h.pointwise t ht,canonical_eq h ht] with v hv he
    rwa [he]
  intro t ht
  refine (h.strong t ht).congr' (Eventually.of_forall fun n => integral_congr_ae ?_)
  filter_upwards [canonical_eq h ht] with v hv
  rw [hv]

theorem local_difference (h : Shape k (d+1) M f) (hx : dist x y ≤ 1) :
    dist (f x) (f y) ≤ M*dist x y := by
  rw [dist_eq_norm] at hx
  have hi := (h.step hx).size.bound y
  rw [inc,add_sub_cancel] at hi
  rw [Real.dist_eq,dist_eq_norm]
  exact hi

theorem cauchy_everywhere (hi : ∀ n, Shape k 1 M (seq n))
    (he : ∀ᵐ v, Tendsto (fun n => seq n v) atTop (𝓝 (g v))) (x : Velocity) :
    CauchySeq (fun n => seq n x) := by
  have hM := (hi 0).nonneg
  refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
  obtain ⟨y,hy,hxy⟩ := (Measure.dense_of_ae he).exists_dist_lt x
    (show 0 < min 1 (ε / (3*M+1)) by positivity)
  change Tendsto (fun n => seq n y) atTop (𝓝 (g y)) at hy
  rw [lt_min_iff,lt_div_iff₀ (by positivity)] at hxy
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hy.cauchySeq (ε/3) (by positivity)
  refine ⟨N,fun i hi' j hj' =>
    (dist_triangle4 _ (seq i y) (seq j y) _).trans_lt ?_⟩
  rw [dist_comm (seq j y) (seq j x)]
  linarith only [local_difference (hi i) hxy.1.le,local_difference (hi j) hxy.1.le,
    hN i hi' j hj',hxy.2,dist_nonneg (x := x) (y := y)]

theorem canonical_pointwise (h : S.Limit φ u) (ht : 0 ≤ t)
    (hi : ∀ n, Shape k 1 M (S.path (φ n) t)) (v : Velocity) :
    Tendsto (fun n => S.path (φ n) t v) atTop (𝓝 (S.representative φ t v)) := by
  obtain ⟨r,hr⟩ := cauchySeq_tendsto_of_complete (cauchy_everywhere
    (seq := fun n => S.path (φ n) t) hi (h.pointwise t ht) v)
  rwa [canonical S φ ht hr]

end Continuation.Partial.Smoothing
end FengWangKac.Boltzmann
