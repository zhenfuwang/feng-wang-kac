import FengWangKac.BoltzmannHSLwnBudget

/-! # Removing invariant energy localizations from the weak master equation -/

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

open Sharp.First

def mask (m : ℕ) (V : Configuration n) := cut m (FengWangKac.energy V)

theorem mask_invariant (m : ℕ) (i j : Fin n) (V : Configuration n) (σ : Direction) :
    mask m (collide i j V σ) = mask m V := by
  simp only [mask,FengWangKac.energy_eq]
  exact congrArg (fun x : ℝ => cut m (n+x)) (congrArg Prod.snd (conserved i j V σ))

theorem mask_range (m : ℕ) (V : Configuration n) : mask m V ∈ Icc (0:ℝ) 1 := cut_mem _ _

theorem mask_smooth (m : ℕ) (hf : ContDiff ℝ 2 F) : ContDiff ℝ 2 (mask m * F) :=
  (((cut_smooth m).comp contDiff_energy).of_le
    (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top))).mul hf

theorem mask_compact (m : ℕ) (F : Configuration n → ℝ) :
    HasCompactSupport (mask m * F) :=
  (cut_compact m).mul_right

theorem weighted_limit (hf : Integrable F) :
    Tendsto (fun m => ∫ V, mask m V * F V) atTop (𝓝 (∫ V,F V)) := by
  refine tendsto_integral_of_dominated_convergence _ (fun m => ?_) hf.norm (fun m => ?_) ?_
  · exact (((cut_smooth m).comp contDiff_energy).continuous).aestronglyMeasurable.mul
      hf.aestronglyMeasurable
  · filter_upwards with V
    rw [norm_mul,Real.norm_of_nonneg (mask_range _ _).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (mask_range _ _).2
  filter_upwards with V
  simpa using (cut_limit (FengWangKac.energy V)).mul_const (F V)

theorem paired_average (ht : Lip G L) (hb : First b) (γ : ℝ)
    (hij : i ≠ j) (V : Configuration n) :
    Boltzmann.average (full b γ) i j G V = Boltzmann.step (full b γ) i j G V := by
  let p := extract i j V
  let H (σ : Direction) := full b γ (p,σ) * jumpDiff i j G V σ
  let R := mirror (incoming p)
  have hi : Integrable H surface := jump_integrable ht hij hb γ V
  have hp := mirror_preserving (incoming p)
  have he (σ : Direction) : full b γ (p,σ) * paired i j G V σ = H σ + H (R σ) := by
    unfold H R
    rw [full_axial b γ p σ,paired,mul_add]
  change 1/2 * (∫ σ, full b γ (p,σ) * paired i j G V σ ∂surface) = ∫ σ,H σ ∂surface
  simp_rw [he]
  have hi' : Integrable (fun σ => H (R σ)) surface := hp.integrable_comp_of_integrable hi
  have hR : (∫ σ,H (R σ) ∂surface) = ∫ σ,H σ ∂surface := hp.integral_comp' H
  rw [integral_add hi hi',hR]
  ring

theorem mask_average (m : ℕ) (b : Angular) (γ : ℝ) (i j : Fin n)
    (G : Configuration n → ℝ) (V : Configuration n) :
    Boltzmann.average (full b γ) i j (mask m * G) V = mask m V * Boltzmann.average (full b γ) i j G V := by
  have hp (σ : Direction) : paired i j (mask m * G) V σ = mask m V * paired i j G V σ := by
    simp only [paired,jumpDiff,Pi.mul_apply,mask_invariant,mul_sub,mul_add]
  simp only [Boltzmann.average,hp,mul_left_comm (full b γ _),integral_const_mul]
  ring

theorem mask_generator (ht : Lip G L) (hb : First b) (γ : ℝ) (m : ℕ) (V : Configuration n) :
    Boltzmann.generator b γ (mask m * G) V = mask m V * master (full b γ) G V := by
  rw [Boltzmann.generator,master,mul_left_comm (mask m V),pairs_mul _ (mask m V)]
  congr 1
  exact pairs_agree fun i j h => by rw [mask_average,paired_average ht hb γ h.ne]

end Marginal
end ParticleFI
end FengWangKac.Boltzmann
