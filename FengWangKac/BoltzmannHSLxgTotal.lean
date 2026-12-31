import FengWangKac.BoltzmannHSLxfTail
import FengWangKac.BoltzmannLinearVariance

/-! # Concentration of additive conserved quantities under the exact particle law -/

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

open Sharp.Rosenthal

/-- The sum can be read from total momentum and total energy alone. -/
def TotalTest (P : Velocity → ℝ) :=
  ∃ G : Velocity × ℝ → ℝ, Measurable G ∧ ∀ n, ∀ V : Configuration n,
    ∑ i, P (V i) = G (momentumEnergy V)

theorem energy_total : TotalTest (fun v => ‖v‖^2) := ⟨_,measurable_snd,fun _ _ => rfl⟩

theorem momentum_total (z : Velocity) : TotalTest (fun v => ⟪v,z⟫_ℝ) := by
  refine ⟨fun p => ⟪p.1,z⟫_ℝ,by fun_prop,fun n V => ?_⟩
  simp only [momentumEnergy,sum_inner]

def testCenter (P f : Velocity → ℝ) := ∫ v, P v * f v

theorem total_mem (h : LogSlice f₀ c C₀ a A₀ L) (hp : QuadraticTest φ₀ B) :
    MemLp (fun v => φ₀ v - testCenter φ₀ f₀) 2 (velocityLaw f₀) := by
  haveI := velocityLaw_prob h.density
  have hh : MemLp φ₀ 2 (velocityLaw f₀) := by
    rw [memLp_two_iff_integrable_sq hp.measurable.aestronglyMeasurable,
      velocityLaw_integrable h.density]
    refine ((Relaxation.weight_int h (by decide : 0 < 4)).const_mul (B^2)).mono'
      ((hp.measurable.pow_const _).mul h.continuous.measurable).aestronglyMeasurable ?_
    filter_upwards with v
    have hu := pow_le_pow_left₀ (norm_nonneg _) (hp.bound v) 2
    rw [Real.norm_eq_abs,sq_abs,mul_pow] at hu
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (h.density.pos _).le),
      Relaxation.weight,← mul_assoc,show 4 = 2*2 by decide,pow_mul,bracket_sq]
    exact mul_le_mul_of_nonneg_right hu (h.density.pos _).le
  exact hh.sub (memLp_const _)

theorem total_iid (h : LogSlice f₀ c C₀ a A₀ L) (hp : QuadraticTest φ₀ B)
    (n : ℕ) :
    Expected (ParticleFisher.law (tensorDensity (N := n) f₀))
      (fun V => ((∑ i, φ₀ (V i)) - n * testCenter φ₀ f₀)^2)
      (n * ∫ v, (φ₀ v - testCenter φ₀ f₀)^2 ∂velocityLaw f₀) := by
  haveI := velocityLaw_prob h.density
  have hz : (∫ v, φ₀ v - testCenter φ₀ f₀ ∂velocityLaw f₀) = 0 := by
    rw [integral_sub ((velocityLaw_integrable h.density).mpr (hp.integrable h))
      (integrable_const _),integral_const,measureReal_univ_eq_one,one_smul,
      velocityLaw_integral h.density,testCenter,sub_self]
  obtain ⟨hi,hh⟩ := Sums.single_variance (total_mem h hp) hz le_rfl n
  rw [h.density.tensor_law]
  simp only [Sums.single,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at hi hh
  exact ⟨hi,hh⟩

end Late
end FengWangKac.Boltzmann
