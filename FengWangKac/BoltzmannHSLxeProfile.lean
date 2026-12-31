import FengWangKac.BoltzmannHSLxeDeviation

/-! # The first two moments of conditional profiles -/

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

theorem profile_high_energy (hQ : Profile F hf h₁ q₁) (hm : Measurable f₀) (hδ : 0 < δ)
    (hi : Integrable (fun v => bracket v^(2+δ) * singleDensity f₀ h₁ v)) :
    SecondLaw (singleDensity f₀ h₁) := by
  have hd := single_law hQ hm
  refine ⟨hd,hi.mono' (by have hh := hd.measurable; fun_prop) (ae_of_all _ fun v => ?_)⟩
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hd.nonneg v))]
  refine mul_le_mul_of_nonneg_right ?_ (hd.nonneg v)
  have hh : bracket v^2 ≤ bracket v^(2+δ) := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le (bracket_ge_one _) (by linarith)
  exact (show ‖v‖^2 ≤ bracket v^2 by rw [bracket_sq]; exact le_add_of_nonneg_left one_pos.le).trans hh

theorem profile_mean (hQ : Profile F hf h₁ q₁) (hm : Measurable g₁)
    (hi : Integrable (fun v => g₁ v * singleDensity f₀ h₁ v)) :
    Integrable (fun Y => ((∑ i, g₁ (Y i))/n) * F Y) ∧
    (∫ Y, ((∑ i, g₁ (Y i))/n) * F Y) = ∫ v, g₁ v * singleDensity f₀ h₁ v := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from (by norm_num : 0 < 2).trans_le hQ.count)
  have hi' : Integrable (fun v => singleDensity f₀ h₁ v * g₁ v) := by
    simpa only [mul_comm _ (g₁ _)] using hi
  have hh (i : Fin n) := (hQ.single_test i hm).1.mpr hi'
  simp only [mul_comm _ (F _),← mul_div_assoc,Finset.mul_sum]
  refine ⟨(integrable_finset_sum _ fun i _ => hh i).div_const _,?_⟩
  rw [integral_div,integral_finset_sum _ fun i _ => hh i]
  simp_rw [fun i => (hQ.single_test i hm).2]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_div_cancel_left₀ _ hn.ne']
  exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)

theorem profile_energy (hQ : Profile F hf h₁ q₁) (hs : SecondLaw (singleDensity f₀ h₁)) :
    Integrable (fun Y => sampleKinetic Y * F Y) ∧
    (∫ Y, sampleKinetic Y * F Y) = LongTime.kinetic (singleDensity f₀ h₁) := by
  simpa only [sampleKinetic,LongTime.kinetic] using
    (profile_mean hQ (g₁ := fun v => ‖v‖^2) energy_test.measurable hs.energy)

theorem profile_project (hQ : Profile F hf h₁ q₁) (hs : SecondLaw (singleDensity f₀ h₁))
    (z : Velocity) :
    Integrable (fun Y => ⟪sampleBulk Y,z⟫_ℝ * F Y) ∧
    (∫ Y, ⟪sampleBulk Y,z⟫_ℝ * F Y) = ⟪bulk (singleDensity f₀ h₁),z⟫_ℝ := by
  have hi : Integrable (fun v => ⟪v,z⟫_ℝ * singleDensity f₀ h₁ v) := by
    refine (hs.totals.firstInt.norm.mul_const ‖z‖).mono' ?_ (ae_of_all _ fun v => ?_)
    · exact ((momentum_test z).measurable.mul hs.density.measurable).aestronglyMeasurable
    rw [norm_mul,norm_smul,Real.norm_eq_abs (⟪v,z⟫_ℝ),mul_comm ‖_‖ ‖v‖,mul_assoc]
    exact (mul_le_mul_of_nonneg_right (abs_real_inner_le_norm v z) (norm_nonneg _)).trans_eq
      (by ring)
  obtain ⟨hh,he⟩ := profile_mean hQ (momentum_test z).measurable hi
  simp_rw [sample_project]
  exact ⟨hh,he.trans (totals_project hs.totals z)⟩

end Late
end FengWangKac.Boltzmann
