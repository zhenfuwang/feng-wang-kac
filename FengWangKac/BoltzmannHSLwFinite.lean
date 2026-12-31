import FengWangKac.BoltzmannHSLwAverage

/-! # The bounded angular resolvent and its two-sided inverse -/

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

open scoped Classical

def generator (b : Angular) : SphereOperator :=
  if hb : b.Cutoff then b.mass • (1 - average hb) else 0

def shifted (b : Angular) (τ : ℝ) : SphereOperator := 1 + τ • generator b

def finite (b : Angular) (τ : ℝ) : SphereOperator := Ring.inverse (shifted b τ)

theorem shifted_apply (b : Angular) (τ : ℝ) (f : SphereFunction) :
    shifted b τ f = f + τ • generator b f := by simp [shifted]

theorem shifted_average (hb : b.Cutoff) (τ : ℝ) (f : SphereFunction) :
    shifted b τ f = (1+τ*b.mass) • f - (τ*b.mass) • average hb f := by
  rw [shifted_apply,generator,dif_pos hb]
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.one_apply]
  module

theorem shifted_unit (hb : b.Cutoff) (ht : 0 < τ) : IsUnit (shifted b τ) := by
  let a := τ*b.mass
  have ha : 0 < a := mul_pos ht hb.mass_pos
  have hp : 0 < 1+a := by positivity
  let T := (a/(1+a)) • average hb
  have hl : ‖T‖ < 1 := by
    refine (ContinuousLinearMap.opNorm_smul_le (a/(1+a)) (average hb)).trans_lt ?_
    rw [Real.norm_of_nonneg (div_nonneg ha.le hp.le)]
    exact (mul_le_of_le_one_right (div_nonneg ha.le hp.le) (average_norm hb)).trans_lt
      ((div_lt_one hp).mpr (by linarith))
  have h₁ : IsUnit (1-T) := isUnit_one_sub_of_norm_lt_one (x := T) hl
  have h₂ : IsUnit (algebraMap ℝ SphereOperator (1+a)) := IsUnit.map _
    (isUnit_iff_ne_zero.mpr hp.ne')
  rw [show shifted b τ = algebraMap ℝ SphereOperator (1+a) * (1-T) by
    rw [← Algebra.smul_def,smul_sub,show T = (a/(1+a)) • average hb from rfl,
      smul_smul,mul_div_cancel₀ _ hp.ne']
    ext f e
    simp only [shifted_average hb,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply,a]]
  exact h₂.mul h₁

theorem finite_shifted (hb : b.Cutoff) (ht : 0 < τ) (f : SphereFunction) :
    finite b τ (shifted b τ f) = f := by
  rw [finite,← ContinuousLinearMap.mul_apply,Ring.inverse_mul_cancel _ (shifted_unit hb ht)]
  rfl

theorem shifted_finite (hb : b.Cutoff) (ht : 0 < τ) (f : SphereFunction) :
    shifted b τ (finite b τ f) = f := by
  rw [finite,← ContinuousLinearMap.mul_apply,Ring.mul_inverse_cancel _ (shifted_unit hb ht)]
  rfl

theorem shifted_bound (hb : b.Cutoff) (ht : 0 < τ) (f : SphereFunction) :
    ‖f‖ ≤ ‖shifted b τ f‖ := by
  have hp := mul_pos ht hb.mass_pos
  rw [shifted_average hb]
  refine le_trans ?_ (norm_sub_norm_le _ _)
  rw [norm_smul,norm_smul,Real.norm_of_nonneg hp.le,Real.norm_of_nonneg (by positivity : 0 ≤ 1+τ*b.mass)]
  linarith only [mul_le_mul_of_nonneg_left (average_bound hb f) hp.le]

theorem finite_bound (hb : b.Cutoff) (ht : 0 < τ) (f : SphereFunction) :
    ‖finite b τ f‖ ≤ ‖f‖ :=
  (shifted_bound hb ht _).trans_eq (congrArg _ (shifted_finite hb ht f))

end ParticleFI
end FengWangKac.Boltzmann
