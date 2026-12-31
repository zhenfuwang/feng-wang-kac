import FengWangKac.BoltzmannHSLwnMask

/-! # Time-integrated dynamics for cylindrical observables -/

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

def action (b : Angular) (γ : ℝ) (F G : Configuration n → ℝ) :=
  ∫ V, F V * master (full b γ) G V

def loose (n : ℕ) (b : Angular) (L I : ℝ) :=
  ‖((n:ℝ)-1)⁻¹‖ * pairs (fun _ _ : Fin n => price b L I)

theorem master_density (b : Angular) (γ : ℝ) (F G : Configuration n → ℝ)
    (V : Configuration n) :
    F V * master (full b γ) G V = ((n:ℝ)-1)⁻¹ * pairs
      (fun i j => F V * Boltzmann.step (full b γ) i j G V) := by
  rw [master,mul_left_comm,pairs_mul _ (F V)]

theorem FisherLaw.integrable_step (hf : FisherLaw F I) (hb : First b)
    (hγ : VerySoft γ) (ht : Lip G L) (i j : Fin n) (hij : i < j) :
    Integrable (fun V => F V * Boltzmann.step (full b γ) i j G V) := by
  simpa only [mul_comm (F _)] using (hf.integrated_step hb hγ hij.ne ht).1

theorem FisherLaw.master (hf : FisherLaw F I) (hb : First b) (hγ : VerySoft γ)
    (ht : Lip G L) : Integrable (fun V => F V * Boltzmann.master (full b γ) G V) ∧
      action b γ F G = ((n:ℝ)-1)⁻¹ * pairs
        (fun i j => ∫ V, F V * Boltzmann.step (full b γ) i j G V) := by
  simp_rw [action,master_density]
  exact ⟨(integrable_pairs (hf.integrable_step hb hγ ht)).const_mul _,by
    rw [integral_const_mul,integral_pairs (hf.integrable_step hb hγ ht)]⟩

theorem FisherLaw.step_mask (hf : FisherLaw F I) (hb : First b) (hγ : VerySoft γ)
    (ht : Lip G L) (m : ℕ) (i j : Fin n) (hij : i < j) :
    Integrable (fun V => mask m V * F V * Boltzmann.step (full b γ) i j G V) ∧
    ‖∫ V, mask m V * F V * Boltzmann.step (full b γ) i j G V‖ ≤ price b L I := by
  have hh := (hf.factor_int hγ hij.ne).scale (mul_nonneg ht.nonneg (angularCost_nonneg b))
  have hm := (((Sharp.First.cut_smooth m).comp contDiff_energy).continuous.aestronglyMeasurable.mul
    hf.integrable.aestronglyMeasurable).mul
      (measurable_step (full b γ) i j ht.cont.measurable).aestronglyMeasurable
  have hu : ∀ᵐ V ∂volume, ‖mask m V * F V * Boltzmann.step (full b γ) i j G V‖ ≤
      (L*angularCost b)*(factor γ (speed (extract i j V))*F V) := by
    filter_upwards [hf.nonneg] with V hv
    rw [norm_mul,Real.norm_of_nonneg (mul_nonneg (mask_range m V).1 hv),mul_comm
      (mask m V * F V),← mul_assoc (L*angularCost b)]
    exact mul_le_mul (step_bound ht hij.ne hb γ V) (mul_le_of_le_one_left hv (mask_range m V).2)
      (mul_nonneg (mask_range m V).1 hv)
      (mul_nonneg (mul_nonneg ht.nonneg (angularCost_nonneg _)) (factor_nonneg _ (speed_nonneg _)))
  exact ⟨hh.integrable.mono' hm hu,(norm_integral_le_of_norm_le hh.integrable hu).trans hh.le⟩

theorem FisherLaw.action_bound (hf : FisherLaw F I) (hb : First b) (hγ : VerySoft γ)
    (ht : Lip G L) (m : ℕ) :
    ‖Boltzmann.action b γ (mask m * G) F‖ ≤ loose n b L I := by
  have he (V : Configuration n) : F V * Boltzmann.generator b γ (mask m * G) V =
      ((n:ℝ)-1)⁻¹ * pairs (fun i j => mask m V * F V * Boltzmann.step (full b γ) i j G V) := by
    rw [mask_generator ht hb,mul_left_comm,← mul_assoc]
    exact master_density b γ (mask m * F) G V
  simp_rw [Boltzmann.action,he]
  rw [integral_const_mul,integral_pairs (fun i j h => (hf.step_mask hb hγ ht m i j h).1),
    norm_mul]
  exact mul_le_mul_of_nonneg_left (pairs_norm fun i j h => (hf.step_mask hb hγ ht m i j h).2)
    (norm_nonneg _)

theorem FisherLaw.action_limit (hf : FisherLaw F I) (hb : First b) (hγ : VerySoft γ)
    (ht : Lip G L) : Tendsto (fun m => Boltzmann.action b γ (mask m * G) F) atTop
      (𝓝 (action b γ F G)) := by
  simp only [Boltzmann.action,mask_generator ht hb,mul_left_comm (F _) (mask _ _)]
  exact weighted_limit (hf.master hb hγ ht).1

end Marginal
end ParticleFI
end FengWangKac.Boltzmann
