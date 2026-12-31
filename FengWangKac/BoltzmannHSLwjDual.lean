import FengWangKac.BoltzmannHSLwiStable
import FengWangKac.KacFisherPropagationFisherTest
import Mathlib.Algebra.QuadraticDiscriminant

/-! # Shifted information dominates compact divergence tests -/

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

open KacFisherPropagation

variable {Y : Configuration n → Velocity}

/-- Affine compact test of a block of the shifted Fisher information. -/
def dual (a c : ℝ) (Y : Configuration n → Velocity) (i : Fin n)
    (F : Configuration n → ℝ) :=
   2*c*(∫ V, particleDivergence Y i V * F V) -
   c^2*((∫ V, ‖Y V‖^2 * F V) + a*(∫ V, ‖Y V‖^2))

theorem dual_point (hf : Core F) (hy : ContDiff ℝ 1 Y) (ha : 0 < a)
    (c : ℝ) (i : Fin n) (V : Configuration n) :
    2*c*(particleDivergence Y i V * F V) ≤ ‖particleGradient F i V‖^2 / (a+F V) +
      c^2*(‖Y V‖^2 * F V + a * ‖Y V‖^2) +
      2*c*particleDivergence (fun W => F W • Y W) i V := by
  rw [particleDivergence_smul (hf.derivative V) (hy.differentiable le_rfl V)]
  have h := sq_nonneg ‖particleGradient F i V + ((a+F V)*c) • Y V‖
  rw [norm_add_sq_real,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,real_inner_smul_right] at h
  have hp := add_pos_of_pos_of_nonneg ha (hf.pos V)
  rw [← sub_le_iff_le_add,← sub_le_iff_le_add,le_div_iff₀ hp]
  linarith only [h]

theorem block_integrable (hf : Core F) (ha : 0 < a) (i : Fin n) :
    Integrable (fun V => ‖particleGradient F i V‖^2 / (a+F V)) := by
  refine (((block_continuous hf.regular i).norm.pow 2).div
    (continuous_const.add hf.regular.continuous) (fun V =>
      (add_pos_of_pos_of_nonneg ha (hf.pos V)).ne')).integrable_of_hasCompactSupport ?_
  simp_rw [div_eq_mul_inv]
  exact (compact_sq_norm (compact_particleGradient hf.derivative hf.compact i)).mul_right

private theorem integrated_test {A B C D E : Configuration n → ℝ}
    (hl : Integrable A) (hb : Integrable B) (hs : Integrable C)
    (hsq : Integrable D) (hi : Integrable E) (he : (∫ V, E V) = 0) (a c : ℝ)
    (hh : ∀ V, 2*c*A V ≤ B V + c^2*(C V + a*D V) + 2*c*E V) :
    2*c*(∫ V,A V) - c^2*((∫ V,C V) + a*(∫ V,D V)) ≤ ∫ V,B V := by
  have hm := integral_mono (hl.const_mul (2*c))
    ((hb.add'' ((hs.add'' (hsq.const_mul a)).const_mul (c^2))).add'' (hi.const_mul (2*c))) hh
  rw [integral_add (hb.add'' ((hs.add'' (hsq.const_mul a)).const_mul (c^2))) (hi.const_mul (2*c)),
    integral_add hb ((hs.add'' (hsq.const_mul a)).const_mul (c^2)),
    integral_const_mul,integral_const_mul,integral_const_mul,integral_add hs (hsq.const_mul a),
    integral_const_mul,he,mul_zero,add_zero] at hm
  exact sub_le_iff_le_add.mpr hm

private theorem div_int (hy : ContDiff ℝ 1 Y)
    (hk : HasCompactSupport Y) (i : Fin n) : Integrable (particleDivergence Y i) :=
  (continuous_particleDivergence hy i).integrable_of_hasCompactSupport (compact_div_one hk i)

private theorem prod_int (hf : Continuous F) (hk : HasCompactSupport F) (hg : Continuous G) :
    Integrable (fun V => F V * G V) := (hf.mul hg).integrable_of_hasCompactSupport hk.mul_right

private theorem sq_int (hy : ContDiff ℝ 1 Y) (hk : HasCompactSupport Y) :
    Integrable (fun V => ‖Y V‖^2) :=
  (hy.continuous.norm.pow 2).integrable_of_hasCompactSupport (compact_sq_norm hk)

private theorem sq_prod_int (hy : ContDiff ℝ 1 Y) (hk : HasCompactSupport Y) (hf : Continuous F) :
    Integrable (fun V => ‖Y V‖^2 * F V) := prod_int (hy.continuous.norm.pow 2) (compact_sq_norm hk) hf

private theorem times_regular (hf : Core F) (hy : ContDiff ℝ 1 Y) :
    ContDiff ℝ 1 (fun V => F V • Y V) := (hf.regular.of_le (by norm_num)).smul hy

private theorem times_compact (hk : HasCompactSupport Y) (F : Configuration n → ℝ) :
    HasCompactSupport (fun V => F V • Y V) := by
  refine HasCompactSupport.of_support_subset_isCompact (show IsCompact (tsupport Y) from hk) ?_
  intro V hV
  apply subset_tsupport
  intro hz
  exact hV (by simp [hz])

theorem dual_block (hf : Core F) (hy : ContDiff ℝ 1 Y) (hk : HasCompactSupport Y)
    (ha : 0 < a) (c : ℝ) (i : Fin n) :
    dual a c Y i F ≤ ∫ V, ‖particleGradient F i V‖^2 / (a+F V) := by
  have hl' := prod_int (continuous_particleDivergence hy i) (compact_div_one hk i) hf.regular.continuous
  have hs := sq_prod_int hy hk hf.regular.continuous
  have hd := times_regular hf hy
  have hi := div_int hd (times_compact hk F) i
  have hb := block_integrable hf ha i
  unfold dual
  exact integrated_test hl' hb hs (sq_int hy hk) hi
    (integral_particleDivergence_one hd (times_compact hk F) i) a c (dual_point hf hy ha c i)

theorem dual_sum (hf : Core F) {Z : Fin n → Configuration n → Velocity}
    (hz : ∀ i, ContDiff ℝ 1 (Z i)) (hk : ∀ i, HasCompactSupport (Z i))
    (ha : 0 < a) (c : ℝ) : (∑ i, dual a c (Z i) i F) ≤ information a F := by
  simp_rw [information,density,blockSum,Finset.sum_div]
  rw [integral_finset_sum _ (fun i _ => block_integrable hf ha i)]
  exact Finset.sum_le_sum fun i _ => dual_block hf (hz i) (hk i) ha c i

end ParticleFI
end FengWangKac.Boltzmann
