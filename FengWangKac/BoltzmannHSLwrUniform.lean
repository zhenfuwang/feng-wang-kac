import FengWangKac.BoltzmannHSLwrDistance

/-! # Uniform convergence of all marginal paths in weighted total variation -/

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

variable {P : ℝ → SphereOperator} {ξ η v w u₀ : Velocity}
variable {A : Velocity →L[ℝ] Velocity} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

variable {α β₀ : ℝ} {π₀ : Equiv.Perm (Fin n)}

namespace Marginal
open LongTime KacFisherPropagation

variable {k : ℕ} {ι : Fin k ↪ Fin n} {i₀ j₀ : Fin k} {X₀ Y₀ : Configuration k}
variable {P₀ Q₀ : Configuration k → ℝ} {Y : Configuration n → Velocity}
variable {C₀ A₀ I : ℝ} {f₀ : Velocity → ℝ}

variable {Z : ∀ n, ℝ → State n} {φ ψ : ℕ → ℕ}
variable {U : ∀ k, ℝ → Configuration k → ℝ}

open Sums

theorem variation2_nonneg (F G : Configuration n → ℝ) : 0 ≤ variation2 F G :=
  integral_nonneg (fun _ => mul_nonneg (weight2_nonneg _) (abs_nonneg _))

theorem Limit.weighted (hu : Limit Z φ U) (hz : Chain b γ f₀ I Z)
    (h : Integrable (fun v => ‖v‖^4 * f₀ v)) (k : ℕ) (T : ℝ) (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ t ∈ Icc (0:ℝ) T, variation2 (block Z k (φ j) t) (U k t) < ε := by
  let B := k * growth b I (fourth f₀) T
  have hp : (0:ℝ) ≤ B := mul_nonneg (Nat.cast_nonneg _) (growth_nonneg (fourth_nonneg hz.density))
  let δ := ε/2/(1+(B+B))
  have hδ : 0 < δ := by unfold δ; positivity
  have he : δ*(B+B) ≤ ε/2 := by
    rw [show ε/2 = δ*(1+(B+B)) from (div_mul_cancel₀ _ (by positivity)).symm]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hδ.le
  let K := 1 + k * δ⁻¹
  have hK : (0:ℝ) < K := by unfold K; positivity
  filter_upwards [hu.uniform k T (ε/2/K) (by positivity),large hu.strict k] with j hj hg t ht
  have hk := Nat.le_of_succ_le hg.2
  have hB : (k:ℝ)*growth b I (fourth f₀) t ≤ B :=
    mul_le_mul_of_nonneg_left (growth_mono ht.1 ht.2) (Nat.cast_nonneg _)
  have hle : K * variation (block Z k (φ j) t) (U k t) < ε/2 := by
    rw [mul_comm]
    exact (lt_div_iff₀ hK).mp (hj t ht)
  have hb := (hz.fourth_block h hg.1 hk ht.1).trans hB
  have hc := (hu.fourth_block hz h k ht.1).trans hB
  refine (variation2_bound (hz.member hg.1 hk ht.1) (hu.law hz k ht.1) hb hc hδ).le.trans_lt ?_
  exact (add_lt_add_of_lt_of_le hle he).trans_eq (add_halves _)

theorem Limit.weighted_point (hu : Limit Z φ U) (hz : Chain b γ f₀ I Z)
    (h : Integrable (fun v => ‖v‖^4 * f₀ v)) (k : ℕ) (ht : 0 ≤ t) :
    Tendsto (fun j => variation2 (block Z k (φ j) t) (U k t)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hu.weighted hz h k t hε] with j hj
  simpa only [Real.dist_eq,sub_zero,abs_of_nonneg (variation2_nonneg _ _)] using
    (show |variation2 (block Z k (φ j) t) (U k t)| < ε by
      rw [abs_of_nonneg (variation2_nonneg _ _)]; exact hj t (right_mem_Icc.mpr ht))

theorem weighted_compare (hf : FisherLaw F I) (hg : FisherLaw G I)
    (he : Expected volume (fun V => quartic V * F V) M)
    (he' : Expected volume (fun V => quartic V * G V) M)
    (hh : Measurable H) (hm : ∀ V, ‖H V‖ ≤ K * weight2 V) :
    |expect F H - expect G H| ≤ K * variation2 F G := by
  rw [expect,expect,← integral_sub (weighted_test_int hf he.integrable hh hm)
    (weighted_test_int hg he'.integrable hh hm),← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le
    ((variation2_bound hf hg he he' one_pos).integrable.const_mul K) ?_).trans_eq
    (integral_const_mul _ _)
  filter_upwards with V
  rw [← mul_sub,norm_mul,Real.norm_eq_abs (F V-G V),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hm _) (abs_nonneg _)

end Marginal
end ParticleFI
end FengWangKac.Boltzmann
