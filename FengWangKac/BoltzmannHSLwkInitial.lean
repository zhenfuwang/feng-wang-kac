import FengWangKac.BoltzmannHSLwkSemigroup
import FengWangKac.BoltzmannAppendixFirst
import FengWangKac.BoltzmannHSUzTransverse
import FengWangKac.Defect

/-! # The initial Fisher constant is exactly the one-velocity energy -/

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

open LongTime Fisher.LocalCap KacFisherPropagation

variable {C₀ A₀ I : ℝ} {f₀ : Velocity → ℝ} {Y : Configuration n → Velocity}

theorem fisher_congr (h : F =ᵐ[volume] G) (hf : ParticleFisherBound F I) :
    ParticleFisherBound G I := by
  have hu (J : Configuration n → ℝ) : (∫ V, J V * G V) = ∫ V, J V * F V := by
    apply integral_congr_ae
    filter_upwards [h] with V hV
    rw [hV]
  intro i X hx hk
  rw [hu (particleDivergence X i),hu (fun V => ‖X V‖^2)]
  exact hf i X hx hk

theorem tensor_cost (hf : LogSlice f₀ c C₀ a A₀ L) (i : Fin n) :
    Integrable (fun V => ‖logGradient f₀ (V i)‖^2 * tensorDensity f₀ V) ∧
    (∫ V, ‖logGradient f₀ (V i)‖^2 * tensorDensity f₀ V) = Fisher.information f₀ := by
  have hs : Integrable (fun v => ‖logGradient f₀ v‖^2 * f₀ v) := by
    simpa only [FisherAt,mul_comm] using fisherAt_int hf
  obtain ⟨hi,he⟩ := tensorDensity_coordinate (g := fun v => ‖logGradient f₀ v‖^2)
    hf.density.integrable hf.density.mass hs i
  refine ⟨hi,he.trans ?_⟩
  simpa only [FisherAt,mul_comm] using fisherAt_integral hf

private theorem prod_int (hf : Continuous F) (hk : HasCompactSupport F) (hg : Continuous G) :
    Integrable (fun V => F V * G V) := (hf.mul hg).integrable_of_hasCompactSupport hk.mul_right

private theorem times_compact (hk : HasCompactSupport Y) (F : Configuration n → ℝ) :
    HasCompactSupport (fun V => F V • Y V) := by
  refine HasCompactSupport.of_support_subset_isCompact (show IsCompact (tsupport Y) from hk) ?_
  intro V hV
  apply subset_tsupport
  intro hz
  exact hV (by simp [hz])

private theorem scalar {A B C D : Configuration n → ℝ} (ha : Integrable A)
    (hb : Integrable B) (hc : Integrable C) (hd : Integrable D)
    (h₀ : (∫ V, D V) = 0) (u : ℝ) (hh : ∀ V, 2*u*A V ≤ B V + u^2*C V + 2*u*D V) :
    2*u*(∫ V,A V) ≤ (∫ V,B V) + u^2*(∫ V,C V) := by
  have h := integral_mono (ha.const_mul (2*u))
    ((hb.add'' (hc.const_mul (u^2))).add'' (hd.const_mul (2*u))) hh
  rw [integral_add (hb.add'' (hc.const_mul (u^2))) (hd.const_mul (2*u)),
    integral_add hb (hc.const_mul (u^2)),integral_const_mul,integral_const_mul,integral_const_mul,
    h₀,mul_zero,add_zero] at h
  exact h

theorem tensor_quadratic (hf : LogSlice f₀ c C₀ a A₀ L) (i : Fin n)
    (hy : ContDiff ℝ 1 Y) (hk : HasCompactSupport Y) (u : ℝ) :
    2*u*(∫ V, particleDivergence Y i V * tensorDensity f₀ V) ≤
      Fisher.information f₀ + u^2 * (∫ V, ‖Y V‖^2 * tensorDensity f₀ V) := by
  have h₁ := Appendix.slice_c1 hf
  have ht : ContDiff ℝ 1 (tensorDensity (N := n) f₀) :=
    contDiff_prod (t := Finset.univ) (f := fun (j : Fin n) (V : Configuration n) => f₀ (V j))
      fun j _ => h₁.comp (contDiff_apply ℝ Velocity j)
  have ha := prod_int (continuous_particleDivergence hy i) (compact_div_one hk i) ht.continuous
  have hc := prod_int (hy.continuous.norm.pow 2) (compact_sq_norm hk) ht.continuous
  have hm : ContDiff ℝ 1 (fun V => tensorDensity f₀ V • Y V) := ht.smul hy
  have hmk := times_compact hk (tensorDensity f₀)
  have hd : Integrable (particleDivergence (fun V => tensorDensity f₀ V • Y V) i) :=
    (continuous_particleDivergence hm i).integrable_of_hasCompactSupport (compact_div_one hmk i)
  obtain ⟨hb,he⟩ := tensor_cost hf i
  rw [← he]
  refine scalar ha hb hc hd (integral_particleDivergence_one hm hmk i) u fun V => ?_
  rw [particleDivergence_smul (ht.differentiable le_rfl V) (hy.differentiable le_rfl V),
    particleGradient_tensorDensity (h₁.differentiable le_rfl) hf.density.pos,real_inner_smul_left]
  have h := mul_nonneg (tensorDensity_nonneg (fun v => (hf.density.pos v).le) V)
    (sq_nonneg ‖logGradient f₀ (V i) + u • Y V‖)
  rw [norm_add_sq_real,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,real_inner_smul_right] at h
  linarith only [h]

theorem tensor_bound (hf : LogSlice f₀ c C₀ a A₀ L) (n : ℕ) :
    ParticleFisherBound (tensorDensity (N := n) f₀) (√(Fisher.information f₀)) := by
  intro i Y hy hk
  let D := ∫ V, particleDivergence Y i V * tensorDensity f₀ V
  let B := ∫ V, ‖Y V‖^2 * tensorDensity f₀ V
  have hI : 0 ≤ Fisher.information f₀ := by
    rw [← fisherAt_integral hf]
    exact integral_nonneg (fisherAt_pos hf.density)
  have hd : discrim B (-2*D) (Fisher.information f₀) ≤ 0 :=
    discrim_le_zero fun z => by
      have h : 2*z*D ≤ Fisher.information f₀ + z^2*B := tensor_quadratic hf i hy hk z
      linarith only [h]
  rw [discrim] at hd
  rw [← sqrt_sq_eq_abs,← sqrt_mul hI]
  exact sqrt_le_sqrt (by change D^2 ≤ Fisher.information f₀ * B; linarith only [hd])

end ParticleFI
end FengWangKac.Boltzmann
