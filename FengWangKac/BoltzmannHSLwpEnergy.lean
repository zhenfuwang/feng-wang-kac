import FengWangKac.BoltzmannHSLwpModulus
import FengWangKac.BoltzmannLongMoments

/-! # Uniform second moments in the hierarchy via the conserved joint law -/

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

variable {Z : ∀ n, ℝ → State n}

def moment (f : Velocity → ℝ) := ∫ v, ‖v‖^2 * f v

theorem total_energy (hf : PositiveDensity f₀) (h : Integrable (fun v => ‖v‖^2 * f₀ v))
    (hl : ParticleLaw f₀ C₀ a F) :
    Integrable (fun V => (∑ j, ‖V j‖^2) * F V) ∧
    (∫ V, (∑ j, ‖V j‖^2) * F V) = n * moment f₀ := by
  let H := tensorDensity (N := n) f₀
  have hi : Integrable H := tensorDensity_integrable hf.integrable
  have hp := ae_of_all volume fun V : Configuration n => (tensorDensity_pos hf.pos V).le
  have hv := hl.bounds.mono fun _ hw => hw.1
  have hm (i : Fin n) := tensorDensity_coordinate (g := fun v => ‖v‖^2)
    hf.integrable hf.mass h i
  change Integrable (fun V => (momentumEnergy V).2 * F V) ∧
    (∫ V, (momentumEnergy V).2 * F V) = _
  rw [← integrable_momentumEnergyLaw_iff hl.integrable hv measurable_snd,
    ← integral_momentumEnergyLaw hl.integrable hv measurable_snd,hl.joint,
    integrable_momentumEnergyLaw_iff hi hp measurable_snd,integral_momentumEnergyLaw hi hp measurable_snd]
  simp only [momentumEnergy,Finset.sum_mul]
  refine ⟨integrable_finset_sum _ (fun j _ => (hm j).1),?_⟩
  rw [integral_finset_sum _ (fun j _ => (hm j).1)]
  simp_rw [fun i => (hm i).2]
  simp [moment]

theorem single_energy (hf : PositiveDensity f₀) (h : Integrable (fun v => ‖v‖^2 * f₀ v))
    (hl : ParticleLaw f₀ C₀ a F) (i : Fin n) :
    Integrable (fun V => ‖V i‖^2 * F V) ∧
    (∫ V, ‖V i‖^2 * F V) = moment f₀ := by
  obtain ⟨hi,he⟩ := total_energy hf h hl
  have hu : Integrable (fun V => ‖V i‖^2 * F V) := by
    refine hi.mono' (((continuous_apply i).norm.pow 2).aestronglyMeasurable.mul
      hl.integrable.aestronglyMeasurable) ?_
    filter_upwards [hl.bounds] with V hV
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hV.1)]
    exact mul_le_mul_of_nonneg_right (Finset.single_le_sum
      (fun j _ => sq_nonneg ‖V j‖) (Finset.mem_univ i)) hV.1
  have hv : Integrable (fun V => F V * ‖V i‖^2) := by simpa only [mul_comm] using hu
  have hh := (sum_marginal (g := fun v => ‖v‖^2) hl.symmetric hv).2
  have hn : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt ((Nat.zero_le i.val).trans_lt i.isLt))
  refine ⟨hu,mul_left_cancel₀ hn ?_⟩
  simp only [marginalMean,mul_comm (F _)] at hh
  exact hh.symm.trans he

theorem Chain.energy (hz : Chain b γ f₀ I Z) (h : Integrable (fun v => ‖v‖^2 * f₀ v))
    (hn : 2 ≤ n) (hk : k ≤ n) (ht : 0 ≤ t) :
    Integrable (fun V => (∑ i, ‖V i‖^2) * block Z k n t V) ∧
    (∫ V, (∑ i, ‖V i‖^2) * block Z k n t V) = k * moment f₀ := by
  obtain ⟨_,_,hw⟩ := hz.equation
  have hl := (hw n hn).law _ ht
  have hu (i : Fin k) :
      Integrable (fun V => ‖V i‖^2 * block Z k n t V) ∧
      (∫ V, ‖V i‖^2 * block Z k n t V) = moment f₀ := by
    rw [block,dif_pos hk]
    obtain ⟨hi,he⟩ := single_energy hz.density h hl (Fin.castLEEmb hk i)
    obtain ⟨hj,he'⟩ := selection_test hz.density (hz.entropy n hn t ht) hl.symmetric hk
      (Fin.castLEEmb hk) ((continuous_apply i).norm.pow 2).measurable
    exact ⟨hj.mp hi,he'.symm.trans he⟩
  simp_rw [Finset.sum_mul]
  refine ⟨integrable_finset_sum _ (fun i _ => (hu i).1),?_⟩
  rw [integral_finset_sum _ (fun i _ => (hu i).1)]
  simp [fun i => (hu i).2]

end Marginal
end ParticleFI
end FengWangKac.Boltzmann
