import FengWangKac.BoltzmannStaticKinetic

/-! # Constants independent of time, reference representatives and testing scale -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Late
open Continuation Continuation.PairLimit
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {m : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n} {Z : ∀ n, ℝ → State n}
variable {seq : ℕ → Velocity → ℝ} {ι : Type*} {φ : ℕ → ℕ} {h : Velocity → ℝ}
variable {I J B' : ℝ}
variable {ρ : Velocity → ℝ} {q₁ : Velocity → ℝ} {q₂ H : Pair → ℝ}
variable {hf : PositiveDensity f} {hg : PositiveDensity g}
variable {E : Type*} [MeasurableSpace E] {π₀ : Measure E}
variable {D₀ : Jump π₀} {y : E → ℝ} {U : E × Direction → ℝ} {P : Event → ℝ}
open ParticleFI ParticleFI.Marginal
variable {a₀ j₀ k₀ n₀ : ℕ} {i₀ i₁ : Fin m}
variable {e : Fin j₀ ⊕ Fin m ≃ Fin n}
open Continuation.Viscosity Continuation.Viscosity.Comparison
namespace Static
variable {x₀ y₀ w₀ z₀ H₁ P₀ D₁ Q₁ S₀ m₀ : ℝ} {k₁ : ℕ} {ξ η : Velocity → ℝ}
variable {T₁ : Finset (Velocity → ℝ)} {r₁ : ℝ}
open Sharp.Rosenthal
variable {Y₁ : ∀ k, Configuration k → ℝ} {Λ₁ : DeFinetti Y₁ I}
variable {P₂ : (Configuration n → ℝ) → ℝ} {M₀ E₁ J₀ a₁ b₁ : ℝ}
variable {P₃ : (Configuration (n-j₀) → ℝ) → ℝ}
variable {r₀ N₀ : ℕ} {F₁ : Configuration k₁ → ℝ} {U₁ : ∀ k, ℝ → Configuration k → ℝ}
open Continuation.Partial.Smoothing Appendix Appendix.ClassicalUpgrade
open EntropySupport KacFisherPropagation
variable {S₁ : Scheme b γ f} {ρ₀ : ℕ → ℕ}
variable {A₁ : Mixture b γ f I U₁}

theorem rep_total (Λ₁ : DeFinetti Y₁ I) (h : f =ᵐ[volume] g) :
    Comparison.total Λ₁ f = Comparison.total Λ₁ g := by
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  exact integral_congr_ae (h.mono fun v hv => by dsimp; rw [hv])

theorem cost (m : ℕ) (B C M I E : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ R : ℝ, 1 ≤ R → ∀ D : ℝ, 0 ≤ D →
      remainder m B C M R I E + 2*price C R * D ≤
        K * ((R^m)⁻¹ + R * D) := by
  let X := (logCost m * B + C*M) * (1+I^2+E)
  let Y := 2*(2+C)
  let K := |X| + |Y| + 1
  have hx : X ≤ K := by unfold K; linarith [le_abs_self X,abs_nonneg Y]
  have hy : Y ≤ K := by unfold K; linarith [le_abs_self Y,abs_nonneg X]
  refine ⟨K,by unfold K; positivity,fun R hR D hD => ?_⟩
  have hr := zero_lt_one.trans_le hR
  rw [mul_add]
  refine add_le_add ?_ ?_
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ (R^m)⁻¹))
    unfold X remainder
    rw [div_eq_mul_inv]
    exact le_of_eq (by ring)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hy (by positivity : 0 ≤ R*D))
  exact le_of_eq (by unfold Y price; ring)

theorem energy_nn (hf : Appendix.Datum f C a L) : 0 ≤ 1 + Marginal.moment f :=
  add_nonneg zero_le_one (integral_nonneg fun v =>
    mul_nonneg (sq_nonneg _) (hf.density.pos v).le)

end Static
end Late
end FengWangKac.Boltzmann
