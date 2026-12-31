import FengWangKac.BoltzmannHSLwwSmooth

/-! # Conditional sections of smooth configuration densities -/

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

variable {F₁ G₁ : Configuration (k+1) → ℝ}

/-- Separate the first velocity while holding the remaining labels fixed. -/
def separateFirst (k : ℕ) : (Configuration k × Velocity) ≃ᵐ Configuration (k+1) :=
  MeasurableEquiv.prodComm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ => Velocity) 0).symm

theorem separateFirst_preserving (k : ℕ) : MeasurePreserving (separateFirst k) :=
  (volume_preserving_piFinSuccAbove (fun _ => Velocity) 0).symm.comp
    Measure.measurePreserving_swap

def row (F : Configuration (k+1) → ℝ) (W : Configuration k) (v : Velocity) : ℝ :=
  F (insertVelocity 0 v W)

theorem row_int (hi : Integrable F₁) :
    Integrable (Function.uncurry (row F₁)) (volume.prod volume) :=
  (separateFirst_preserving k).integrable_comp_of_integrable hi

theorem row_meas (hm : Measurable F₁) :
    Measurable (Function.uncurry (row F₁)) :=
  hm.comp (separateFirst k).measurable

theorem insert_affine (W : Configuration k) :
    (fun v => insertVelocity 0 v W) = fun v => insertVelocity 0 0 W + injectionAt 0 v := by
  funext v i
  induction i using Fin.cases with
  | zero => simp only [insertVelocity_same,Pi.add_apply,injection_eq,if_true,zero_add]
  | succ j =>
    have he (v : Velocity) : insertVelocity 0 v W j.succ = W j := by
      simpa only [Fin.succAbove_zero] using insertVelocity_other 0 v W j
    simp only [he,Pi.add_apply,injection_eq,if_neg (Fin.succ_ne_zero j),add_zero]

theorem row_c1 (hf : ContDiff ℝ 1 F₁) (W : Configuration k) :
    ContDiff ℝ 1 (row F₁ W) := by
  suffices h : ContDiff ℝ 1 (fun v => insertVelocity 0 v W) from hf.comp h
  rw [insert_affine]
  exact contDiff_const.add (injectionAt _).contDiff

theorem row_deriv (hf : Differentiable ℝ F₁) (W : Configuration k) (v z : Velocity) :
    fderiv ℝ (row F₁ W) v z =
      ⟪z,particleGradient F₁ 0 (insertVelocity 0 v W)⟫_ℝ := by
  have h : HasFDerivAt (fun v => insertVelocity 0 v W) (injectionAt 0) v := by
    rw [insert_affine]
    exact ((injectionAt 0).hasFDerivAt).const_add _
  rw [real_inner_comm,← injection_deriv (hf _)]
  exact DFunLike.congr_fun (((hf (insertVelocity 0 v W)).hasFDerivAt.comp v h).fderiv) z

theorem smooth_sections (hf : ContDiff ℝ 1 F₁) (hg : Measurable G₁)
    (hJ : Expected volume G₁ K) (hp : ∀ V, 0 ≤ G₁ V)
    (hd : ∀ V z, 2 * ⟪z,particleGradient F₁ 0 V⟫_ℝ ≤ ‖z‖^2 * F₁ V + G₁ V) :
    MeanCost volume (row F₁) K := by
  have hi := row_int hJ.integrable
  refine ⟨fun W => ∫ v, row G₁ W v,
    (row_meas hg).stronglyMeasurable.integral_prod_right'.measurable,
    ⟨hi.integral_prod_left,?_⟩,?_⟩
  · exact (integral_prod _ hi).symm.trans_le
      (((separateFirst_preserving k).integral_comp' G₁).trans_le hJ.le)
  filter_upwards [hi.prod_right_ae] with W hW
  refine ⟨integral_nonneg fun _ => hp _,OneCost.of_dual (row_c1 hf W) hW fun v z => ?_⟩
  rw [row_deriv (hf.differentiable le_rfl)]
  exact hd _ _

end Marginal
end ParticleFI
end FengWangKac.Boltzmann
