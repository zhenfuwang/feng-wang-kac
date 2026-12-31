import FengWangKac.BoltzmannHSLxeBound

/-! # Conditional momentum and energy discrepancies by duality -/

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

private theorem norm_probe (v : Velocity) : ∃ z : Velocity, ‖z‖ ≤ 1 ∧ ⟪v,z⟫_ℝ = ‖v‖ := by
  by_cases hv : v = 0
  · exact ⟨0,by simp,by simp [hv]⟩
  have hh := norm_pos_iff.mpr hv
  refine ⟨‖v‖⁻¹ • v,?_,?_⟩
  · rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hh.le),inv_mul_cancel₀ hh.ne']
  rw [real_inner_smul_right,real_inner_self_eq_norm_sq,pow_two,← mul_assoc,
    inv_mul_cancel₀ hh.ne',one_mul]

private theorem abs_probe (s : ℝ) : ∃ a : ℝ, |a| ≤ 1 ∧ a*s = |s| := by
  rcases le_total 0 s with h|h
  · exact ⟨1,by simp,by rw [one_mul,abs_of_nonneg h]⟩
  exact ⟨-1,by simp,by rw [neg_one_mul,abs_of_nonpos h]⟩

theorem profile_deviation (hQ : Profile F hf h₁ q₁) (hm : Measurable f₀) (hδ : 0 < δ)
    (hi : Integrable (fun v => bracket v^(2+δ) * singleDensity f₀ h₁ v))
    (f : Velocity → ℝ) :
    ‖bulk (singleDensity f₀ h₁) - bulk f‖ +
      |LongTime.kinetic (singleDensity f₀ h₁) - LongTime.kinetic f| ≤
        ∫ Y, deviation f Y * F Y := by
  let g := singleDensity f₀ h₁
  obtain ⟨z,hz,hv⟩ := norm_probe (bulk g - bulk f)
  obtain ⟨a,ha,ht⟩ := abs_probe (LongTime.kinetic g - LongTime.kinetic f)
  have hs := profile_high_energy hQ hm hδ hi
  obtain ⟨h₁,h₂⟩ := profile_project hQ hs z
  obtain ⟨h₃,h₄⟩ := profile_energy hQ hs
  have h₅ := hQ.particle.integrable_left.const_mul ⟪bulk f,z⟫_ℝ
  have h₆ := hQ.particle.integrable_left.const_mul (LongTime.kinetic f)
  have hu := (h₁.sub' h₅).add'' ((h₃.sub' h₆).const_mul a)
  refine le_trans ?_ (integral_mono_ae hu (profile_dev_int hQ hm hδ hi f) ?_)
  · rw [integral_add (h₁.sub' h₅) ((h₃.sub' h₆).const_mul a),integral_sub h₁ h₅,
      integral_const_mul,integral_const_mul,integral_sub h₃ h₆,integral_const_mul,hQ.particle.mass,
      mul_one,mul_one,h₂,h₄,← inner_sub_left]
    exact (congrArg₂ (· + ·) hv ht).symm.le
  filter_upwards [hQ.particle.nonneg] with Y hY
  have hp : ⟪sampleBulk Y - bulk f,z⟫_ℝ ≤ ‖sampleBulk Y - bulk f‖ :=
    (real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hz)
  have he : a*(sampleKinetic Y - LongTime.kinetic f) ≤ |sampleKinetic Y - LongTime.kinetic f| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) ha
  rw [inner_sub_left] at hp
  exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right (add_le_add hp he) hY)

end Late
end FengWangKac.Boltzmann
