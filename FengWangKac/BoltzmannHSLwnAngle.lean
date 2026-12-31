import FengWangKac.BoltzmannHSLwmApproximation

/-! # Absolute angular estimates for the unregularized particle generator -/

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

/-- A uniform bound on increments in the product sup norm. -/
structure Lip (F : Configuration n → ℝ) (L : ℝ) : Prop where
  nonneg : 0 ≤ L
  cont : Continuous F
  modulus : ∀ V W, ‖F V - F W‖ ≤ L * ‖V-W‖

theorem lip_of_test (hf : TestBound F L) : Lip F L :=
  ⟨hf.nonneg,hf.smooth.continuous,fun V W =>
    Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hf.smooth.differentiable (by norm_num) z)
      (fun z _ => hf.first z) (convex_univ) (mem_univ _) (mem_univ _)⟩

theorem Lip.pull (hf : Lip P₀ L) (ι : Fin k ↪ Fin n) : Lip (P₀ ∘ select ι) L := by
  refine ⟨hf.nonneg,hf.cont.comp (select_regular ι).continuous,fun V W =>
    (hf.modulus _ _).trans (mul_le_mul_of_nonneg_left ?_ hf.nonneg)⟩
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => norm_le_pi_norm (V-W) (ι i)

def angularCost (b : Angular) := ∫ σ, b (dot pole σ)*arccos (dot pole σ) ∂surface

theorem angularCost_eq (b : Angular) (e : Direction) :
    (∫ σ, b (dot e σ)*arccos (dot e σ) ∂surface) = angularCost b :=
  angular_integral (fun x => b x * arccos x) e pole

theorem angularCost_nonneg (b : Angular) : 0 ≤ angularCost b :=
  integral_nonneg fun _ => mul_nonneg (b.nonneg _) (arccos_nonneg _)

def factor (γ r : ℝ) := r^γ * r

theorem factor_nonneg (γ : ℝ) (hr : 0 ≤ r) : 0 ≤ factor γ r :=
  mul_nonneg (rpow_nonneg hr _) hr

theorem single_jump (hf : Lip F L) (hij : i ≠ j) (V : Configuration n) (σ : Direction) :
    let p := extract i j V
    ‖jumpDiff i j F V σ‖ ≤ L * (speed p * arccos (dot (incoming p) σ)) := by
  refine (hf.modulus _ _).trans (mul_le_mul_of_nonneg_left ?_ hf.nonneg)
  rw [collide_eq_add hij,add_sub_cancel_left]
  let p := extract i j V
  refine (impulse_norm _ _ _).trans ?_
  rw [shift,norm_smul,Real.norm_of_nonneg (div_nonneg (speed_nonneg _) zero_le_two)]
  exact mul_le_mul (half_le_self (speed_nonneg _))
    ((norm_sub_rev _ _).trans_le (Fisher.Weighted.chord_le_angle _ _))
    (norm_nonneg _) (speed_nonneg _)

theorem jump_bound (hf : Lip F L) (hij : i ≠ j) (b : Angular) (γ : ℝ)
    (V : Configuration n) (σ : Direction) :
    let p := extract i j V
    ‖full b γ (p,σ) * jumpDiff i j F V σ‖ ≤
      (L * factor γ (speed p)) * (b (dot (incoming p) σ)*arccos (dot (incoming p) σ)) := by
  intro p
  rw [norm_mul,Real.norm_of_nonneg ((full b γ).nonneg _)]
  by_cases hz : speed p = 0
  · simp only [full,isotropic,hz,if_true,factor,mul_zero,zero_mul,le_refl]
  refine (mul_le_mul_of_nonneg_left (single_jump hf hij V σ) ((full b γ).nonneg _)).trans_eq ?_
  rw [full_eq hz]
  unfold factor cosine dot p
  ring

theorem jump_integrable (hf : Lip F L) (hij : i ≠ j) (hb : First b) (γ : ℝ)
    (V : Configuration n) :
    Integrable (fun σ => full b γ (extract i j V,σ) * jumpDiff i j F V σ) surface :=
  ((hb.moment _).const_mul _).mono'
    (((full b γ).measurable.comp measurable_prodMk_left).aestronglyMeasurable.mul
      (continuous_jumpDiff hf.cont i j V).aestronglyMeasurable)
    (ae_of_all _ (jump_bound hf hij b γ V))

theorem step_bound (hf : Lip F L) (hij : i ≠ j) (hb : First b) (γ : ℝ)
    (V : Configuration n) :
    ‖Boltzmann.step (full b γ) i j F V‖ ≤
      (L * angularCost b) * factor γ (speed (extract i j V)) := by
  let p := extract i j V
  refine (norm_integral_le_of_norm_le
    ((hb.moment (incoming p)).const_mul (L * factor γ (speed p)))
    (ae_of_all _ (jump_bound hf hij b γ V))).trans_eq ?_
  rw [integral_const_mul,angularCost_eq]
  ring

end Marginal
end ParticleFI
end FengWangKac.Boltzmann
