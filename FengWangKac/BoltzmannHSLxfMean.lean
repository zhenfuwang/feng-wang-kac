import FengWangKac.BoltzmannHSLxeJensen
import FengWangKac.BoltzmannDensityKL

/-! # Centered scores of an exchangeable finite population -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Late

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

open JointEntropyPair Sharp Sums InformationTheory LongTime KacFisherPropagation
open ParticleFI ParticleFI.Marginal Continuation

variable {k : ℕ} {ι : Fin k ↪ Fin n} {i₀ j₀ : Fin k} {X₀ Y₀ : Configuration k}
variable {P₀ Q₀ : Configuration k → ℝ} {Y : Configuration n → Velocity}
variable {C₀ A₀ I : ℝ} {f₀ : Velocity → ℝ}

variable {m : ℕ} {j₁ : Fin n} {i₁ i₂ : Fin m}
variable {ξ₀ : Velocity} {h₁ h₂ g₁ g₂ : Velocity → ℝ}
variable {M₀ M₁ M₂ K₁ K₂ δ₀ c₀ a₀ B : ℝ}
variable {L₁ L₂ : Configuration n → ℝ}
variable {V₁ V₂ : Configuration m}
variable {V₃ : Fin n → Configuration n → ℝ}
variable {μ : Measure (Configuration n)}
variable {q₁ q₂ : Pair → ℝ}

variable {hf : PositiveDensity f₀}
variable {H₀ : Configuration n → ℝ}

variable {φ₀ ψ₀ : Velocity → ℝ}

def sampleMean (P : Velocity → ℝ) (V : Configuration n) := (∑ i, P (V i)) / n

def score (P : Velocity → ℝ) (i : Fin n) (V : Configuration n) :=
  P (V i) - sampleMean P V

theorem sampleMean_meas (hp : Measurable φ₀) (n : ℕ) :
    Measurable (sampleMean φ₀ (n := n)) := by
  unfold sampleMean
  fun_prop

theorem sampleMean_permute (P : Velocity → ℝ) (V : Configuration n)
    (π₀ : Equiv.Perm (Fin n)) :
    sampleMean P (V ∘ π₀) = sampleMean P V :=
  congrArg (fun x : ℝ => x / n) (Equiv.sum_comp π₀ (fun i => P (V i)))

theorem sampleMean_bound (hn : 0 < (n:ℝ)) (hb : ∀ v, |φ₀ v| ≤ B) (V : Configuration n) :
    |sampleMean φ₀ V| ≤ B := by
  rw [sampleMean,abs_div,abs_of_pos hn,div_le_iff₀ hn]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (fun i _ => hb (V i))).trans_eq ?_)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm]

theorem score_sum (P : Velocity → ℝ) (hn : 0 < (n:ℝ)) (V : Configuration n) :
    ∑ i, score P i V = 0 := by
  unfold score
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    sampleMean,mul_div_cancel₀ _ hn.ne',sub_self]

theorem particle_expected_iff (hF : ParticleLaw f₀ C₀ a₀ F) :
    Expected (ParticleFisher.law F) H₀ M ↔
      Expected volume (fun V => H₀ V * F V) M := by
  have hp := hF.bounds.mono fun _ h => h.1
  have h : Integrable H₀ (ParticleFisher.law F) ↔ Integrable (fun V => H₀ V * F V) := by
    rw [ParticleFisher.law,integrable_withDensity_iff_integrable_smul₀'
      hF.integrable.aemeasurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integrable_congr ?_
    filter_upwards [hp] with V hv
    rw [ENNReal.toReal_ofReal hv,smul_eq_mul,mul_comm]
  have he := ParticleFisher.integral_law hF.integrable hp H₀
  exact ⟨fun g => ⟨h.mp g.integrable,he.symm.trans_le g.le⟩,
    fun g => ⟨h.mpr g.integrable,he.trans_le g.le⟩⟩

theorem balanced_score (hF : ParticleLaw f₀ C₀ a₀ F) (hn : 0 < (n:ℝ))
    (hp : Measurable φ₀) (hb : ∀ v, |φ₀ v| ≤ B) :
    Balanced (ParticleFisher.law F) (score φ₀) ((B+B)^2) := by
  have h₀ := hF.bounds.mono fun _ h => h.1
  haveI := particle_law_probability hF.integrable h₀ hF.mass
  have hm (i : Fin n) : Measurable (score φ₀ i) :=
    (hp.comp (measurable_pi_apply i)).sub (sampleMean_meas hp n)
  have hs (i j : Fin n) (V : Configuration n) :
      ‖score φ₀ i V * score φ₀ j V‖ ≤ (B+B)^2 := by
    have hl (k) : |score φ₀ k V| ≤ B+B :=
      (abs_sub _ _).trans (add_le_add (hb _) (sampleMean_bound hn hb V))
    rw [Real.norm_eq_abs,abs_mul,pow_two]
    exact mul_le_mul (hl i) (hl j) (abs_nonneg _) ((abs_nonneg _).trans (hl i))
  refine ⟨score_sum φ₀ hn,fun i j => Integrable.of_bound
      ((hm i).mul (hm j)).aestronglyMeasurable _ (ae_of_all _ (hs i j)),fun i => ?_,?_⟩
  · refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    exact (norm_integral_le_of_norm_le_const (ae_of_all _ (hs i i))).trans_eq
      (by rw [measureReal_univ_eq_one,mul_one])
  intro i j k hij hik
  obtain ⟨π₀,hi,hj⟩ := Sharp.Ghost.pair_permutation hik hij
  have he := Sharp.Lower.relabel_test hF.symmetric π₀ (fun V => score φ₀ i V * score φ₀ k V)
  rw [ParticleFisher.integral_law hF.integrable h₀,ParticleFisher.integral_law hF.integrable h₀]
  simpa only [score,sampleMean_permute,Function.comp_apply,hi,hj,mul_comm (F _)] using he

end Late
end FengWangKac.Boltzmann
