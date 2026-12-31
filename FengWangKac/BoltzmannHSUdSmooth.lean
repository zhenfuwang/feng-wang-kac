import FengWangKac.BoltzmannHSUdDyadic
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! # Summation of the dyadic derivatives and reconstruction of the Hessian -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Appendix.ClassicalUpgrade.Third
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {v w x y z ξ η ξ' η' : Velocity} {f g : Velocity → ℝ}
variable {u : ℝ → Velocity → ℝ} {H J : ℝ → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ} {b : Angular} {X : Spin}
variable {p q p' q' : ℝ}

variable {h α μ σ : ℝ}

open Decay
theorem converge {P : ℕ → Velocity → Velocity →L[ℝ] ℝ} {b : ℕ → ℝ}
    (hb : Summable b) (hp : ∀ n v, ‖P (n+1) v - P n v‖ ≤ b n) :
    ∃ G, TendstoUniformly P G atTop := by
  let G (v : Velocity) := ∑' n, (P (n+1) v - P n v)
  have he := tendstoUniformly_tsum_nat (f := fun n v => P (n+1) v - P n v) hb hp
  refine ⟨fun v => G v + P 0 v,Metric.tendstoUniformly_iff.mpr fun ε hε => ?_⟩
  filter_upwards [Metric.tendstoUniformly_iff.mp he ε hε] with n hn v
  have hi := hn v
  change dist (G v) _ < ε at hi
  rw [Finset.sum_range_sub (fun n => P n v)] at hi
  rw [← dist_add_right _ _ (P 0 v),sub_add_cancel] at hi
  exact hi

theorem Modulus.component (hm : Modulus f α B) (hf : Control f M)
    (hc : ContDiff ℝ 1 f) (ha : 0 < α) (hB : 0 < B) (hξ : ‖ξ‖ ≤ 1) :
    ContDiff ℝ 1 (fun v => fderiv ℝ f v ξ) := by
  obtain ⟨r,hr,hs⟩ := small_eventually
  let P (n : ℕ) := r*(1/2:ℝ)^n
  have hp (n : ℕ) : 0 < P n := by unfold P; positivity
  have hu (n : ℕ) : Small (P n) := hs _ ⟨hp n,
    mul_le_of_le_one_right hr.le (pow_le_one₀ (by norm_num) (by norm_num))⟩
  have hl : Tendsto P atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall hp⟩
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul r
  have hj : Summable (fun n => (B+4*M)*(P n)^(α/2)) := by
    have ht : (1/2:ℝ)^(α/2) < 1 :=
      Real.rpow_lt_one (by norm_num) (by norm_num) (half_pos ha)
    have hi := (summable_geometric_of_lt_one (by positivity) ht).mul_left
      ((B+4*M)*r^(α/2))
    refine hi.congr fun n => ?_
    rw [show P n = r*(1/2:ℝ)^n from rfl,Real.mul_rpow hr.le (by positivity),
      ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 1/2),← mul_assoc,
      ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 1/2),mul_comm (α/2)]
  let H (n : ℕ) := fderiv ℝ (diff ξ (P n) f)
  have hd (n : ℕ) (v : Velocity) :
      ‖H (n+1) v - H n v‖ ≤ (B+4*M)*(P n)^(α/2) := by
    have he : P (n+1) = P n / 2 := by unfold P; rw [pow_succ]; ring
    unfold H
    rw [he]
    exact hm.derivative hf hc ha hB (hu n) hξ v
  obtain ⟨G,hG⟩ := converge hj hd
  have hh (v : Velocity) : HasFDerivAt (fun x => fderiv ℝ f x ξ) (G v) v :=
    hasFDerivAt_of_tendstoUniformly hG
      (fun n x => ((diff_c1 hc ξ (P n)).differentiable le_rfl x).hasFDerivAt)
      (fun w => (diff_limit hc ξ w).comp hl) v
  refine contDiff_one_iff_fderiv.mpr ⟨fun v => (hh v).differentiableAt,?_⟩
  rw [funext fun v => (hh v).fderiv]
  exact hG.continuous (Eventually.of_forall fun n =>
    (contDiff_one_iff_fderiv.mp (diff_c1 hc ξ (P n))).2)

theorem Modulus.smooth (hm : Modulus f α B) (hf : Control f M)
    (hc : ContDiff ℝ 1 f) (ha : 0 < α) (hB : 0 < B) : ContDiff ℝ 2 f := by
  refine (contDiff_succ_iff_fderiv (n := 1)).mpr
    ⟨hc.differentiable le_rfl,by simp,?_⟩
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  let π' := fun i : Fin 3 => (EuclideanSpace.proj i : Velocity →L[ℝ] ℝ)
  have he : fderiv ℝ f = fun v => ∑ i, (fderiv ℝ f v (e i)) • π' i := by
    ext v y
    conv_lhs => rw [← e.sum_repr y,map_sum]
    rw [ContinuousLinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,smul_eq_mul,mul_comm]
    rfl
  rw [he]
  exact ContDiff.sum fun i _ =>
    (hm.component hf hc ha hB (e.norm_eq_one i).le).smul contDiff_const

end Appendix.ClassicalUpgrade.Third
end FengWangKac.Boltzmann
