import FengWangKac.BoltzmannHSLwwFatou

/-! # Recovering weak Fisher information by one-label integration by parts -/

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

open Continuation.Viscosity Sums

variable {A₁ : ∀ k, Configuration k → ℝ}

variable {f₁ g₁ j₁ d₁ : Velocity → ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {R₁ : Ω → Velocity → ℝ} {S₁ : ℕ → Ω → Velocity → ℝ}
variable {J₁ : Ω → ℝ} {J₂ : ℕ → Ω → ℝ}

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


theorem OneCost.of_dual (hf : ContDiff ℝ 1 f₁) (hj : Integrable j₁)
    (ht : ∀ v z, 2 * fderiv ℝ f₁ v z ≤ ‖z‖^2 * f₁ v + j₁ v) :
    OneCost f₁ (∫ v, j₁ v) := by
  intro Y hy hk u
  have hh : ContDiff ℝ 1 (tensorDensity (N := 1) f₁) :=
    contDiff_prod (t := Finset.univ) (f := fun (j : Fin 1) (V : Configuration 1) => f₁ (V j))
      fun j _ => hf.comp (contDiff_apply ℝ Velocity j)
  have ha := prod_int (continuous_particleDivergence hy 0) (compact_div_one hk 0) hh.continuous
  have hc := prod_int (hy.continuous.norm.pow 2) (compact_sq_norm hk) hh.continuous
  have hm : ContDiff ℝ 1 (fun V => tensorDensity f₁ V • Y V) := hh.smul hy
  have hmk := times_compact hk (tensorDensity f₁)
  have hd : Integrable (particleDivergence (fun V => tensorDensity f₁ V • Y V) 0) :=
    (continuous_particleDivergence hm 0).integrable_of_hasCompactSupport (compact_div_one hmk 0)
  have hs := single_preserving.symm single
  rw [sub_le_iff_le_add,← hs.integral_comp' j₁]
  refine scalar ha (hs.integrable_comp_of_integrable hj) hc hd
    (integral_particleDivergence_one hm hmk 0) u fun V => ?_
  rw [particleDivergence_smul (hh.differentiable le_rfl V) (hy.differentiable le_rfl V)]
  obtain ⟨v,rfl⟩ := single.surjective V
  have h := ht v ((-u) • Y (single v))
  have he : tensorDensity f₁ ∘ single = f₁ := funext (single_product f₁)
  have hd := single_deriv (hh.differentiable le_rfl) v ((-u) • Y (single v))
  rw [he] at hd
  rw [hd,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,neg_sq,real_inner_smul_right] at h
  rw [single_product,Function.comp_apply,MeasurableEquiv.symm_apply_apply]
  linarith only [h]

end Marginal
end ParticleFI
end FengWangKac.Boltzmann
