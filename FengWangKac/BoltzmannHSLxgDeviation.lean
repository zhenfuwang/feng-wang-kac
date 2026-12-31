import FengWangKac.BoltzmannHSLxgScalar

/-! # Uniform convergence in mean of unrevealed momentum and kinetic energy -/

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

private theorem projected_norm (v : Velocity) :
    ‖v‖ ≤ ∑ i : Fin 3, |⟪v,(EuclideanSpace.basisFun (Fin 3) ℝ) i⟫_ℝ| := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  have he : (∑ i, ⟪v,e i⟫_ℝ • e i) = v := by
    simpa only [real_inner_comm v] using e.sum_repr' v
  calc
    ‖v‖ = ‖∑ i, ⟪v,e i⟫_ℝ • e i‖ := by rw [he]
    _ ≤ _ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_smul,e.norm_eq_one,mul_one,Real.norm_eq_abs]

theorem unrevealed_deviation (hf : LogSlice f₀ c C₀ a A₀ L) (hδ : 0 < δ)
    (hε : 0 < ε) (M : ℝ) :
    ∃ m₀ : ℕ, 0 < m₀ ∧ ∀ n m : ℕ, m₀ ≤ m → ∀ (F : Configuration n → ℝ) (C a : ℝ),
      ParticleLaw f₀ C a F →
      (∀ i : Fin n, Expected volume (fun V => bracket (V i)^(2+δ) * F V) M) →
      ∀ ι : Fin m ↪ Fin n, Expected volume (fun V => deviation f₀ (V ∘ ι) * F V) ε := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  have h₀ := sample_convergence hf hδ (show 0 < ε/4 by positivity) M energy_test energy_total
  have h₁ := eventually_all.mpr (fun i : Fin 3 =>
    sample_convergence hf hδ (show 0 < ε/4 by positivity) M
      (momentum_test (e i)) (momentum_total (e i)))
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h₀.and h₁)
  refine ⟨N+1,Nat.succ_pos _,fun n m hm F C a hF hh ι => ?_⟩
  obtain ⟨h₂,h₃⟩ := hN m (by omega)
  have he : Expected (ParticleFisher.law F)
      (fun V => |sampleKinetic (V ∘ ι) - LongTime.kinetic f₀|) (ε/4) :=
    h₂ n F C a hF hh ι
  have hu (i : Fin 3) : Expected (ParticleFisher.law F)
      (fun V => |⟪sampleBulk (V ∘ ι) - bulk f₀,e i⟫_ℝ|) (ε/4) := by
    simp_rw [inner_sub_left,sample_project,← totals_project (totals hf)]
    exact h₃ i n F C a hF hh ι
  have hv := Expected.sum (u := fun i (V : Configuration n) =>
    |⟪sampleBulk (V ∘ ι) - bulk f₀,e i⟫_ℝ|) (b := fun _ => ε/4) Finset.univ (fun i _ => hu i)
  have hn : (∑ _ : Fin 3, ε/4) + ε/4 ≤ ε := by
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    norm_num
    linarith
  exact (particle_expected_iff hF).mp (((hv.add he).trans hn).mono
    ((deviation_meas f₀ m).comp (measurable_pi_lambda _ fun _ => measurable_pi_apply _))
    (fun _ => deviation_nonneg _ _) (fun _ => add_le_add (projected_norm _) le_rfl))

end Late
end FengWangKac.Boltzmann
