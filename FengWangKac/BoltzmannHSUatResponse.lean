import FengWangKac.BoltzmannHSUatAverage

/-! # Uniform integrability of the mixed drift from the mean conditional Fisher bound -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology InnerProductSpace ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
open Fisher Fisher.Temporal JointEntropyPair Sharp Sums Appendix LongTime
open Appendix.ClassicalUpgrade

variable {c C a A L B K M R U T t s d δ ε τ γ l D ν₀ κ η ρ θ Λ H I : ℝ}
variable {f g h ψ ϕ : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n m r k j : ℕ} {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {W : Rate} {α q x y z F G r₀ : ℝ}
variable {X : Spin} {P : Spin × Velocity → ℝ} {p : Pair} {e : Event}
variable {Z Φ : ℝ → ℝ}
variable {J : ℝ} {W' : Rate} {E : Event → ℝ}

open ParticleFI ParticleFI.Marginal KacFisherPropagation
variable {seq : ℕ → Velocity → ℝ} {ρ₀ : ℝ}
variable {U₀ : ∀ k, ℝ → Configuration k → ℝ} {r₁ : ℕ → ℝ}
variable {P₀ Q₀ : Configuration k → ℝ} {Y : ∀ k, Configuration k → ℝ}
variable {F₁ : ℕ → Configuration k → ℝ} {i j₁ : Fin k}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {Λ₀ : DeFinetti Y I} {σ : Direction}
variable {P₁ : Configuration (k+1) → ℝ} {i₁ : Fin (k+1)} {V : Configuration k}

variable {Φ₁ Φ₂ Q Z₁ : ℝ → ℝ} {p₀ : Polynomial ℝ}
def cost (b : Angular) (K I : ℝ) := K * ((1+I^2)*ClassicalUpgrade.moment b)

theorem cost_nonneg (hb : FirstMoment b) (hK : 0 ≤ K) (I : ℝ) :
    0 ≤ cost b K I :=
  mul_nonneg hK (mul_nonneg (by positivity) hb.nonneg)

theorem mixed_flow (hp : Probe ψ K) (Λ₀ : DeFinetti Y I)
    (hb : FirstMoment b) (hγ : VerySoft γ) :
    Expected Λ₀.μ (fun ξ => ‖flow (full b γ) (Λ₀.f ξ) ψ‖) (cost b K I) := by
  obtain ⟨J,_,hJ,hq⟩ := Λ₀.fisher
  have hi := (((Expected.const Λ₀.μ 1).add hJ).scale hb.nonneg).scale hp.nonneg
  refine (hi.trans (le_of_eq (by rw [cost,mul_comm (ClassicalUpgrade.moment b)]))).mono_ae
    (flow_measurable Λ₀ _ hp.meas).norm (ae_of_all _ fun _ => norm_nonneg _) ?_
  filter_upwards [hq] with ξ hξ
  have hh := Λ₀.density ξ
  exact (hp.bound_flow hh hγ (inverse_rough hh hξ.2) (sq_nonneg _) hb).trans_eq (by ring)

theorem SmoothProbe.response_int (hp : SmoothProbe ψ K M) (Λ₀ : DeFinetti Y I)
    (hb : FirstMoment b) (hγ : VerySoft γ) (hΦ : Continuous Φ) :
    Integrable (fun ξ => Φ (scalar ψ (Λ₀.f ξ))*flow (full b γ) (Λ₀.f ξ) ψ) Λ₀.μ := by
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0:ℝ) M) hΦ.continuousOn
  have hi := (integrable_norm_iff
    (flow_measurable Λ₀ _ hp.meas).aestronglyMeasurable).mp
      (mixed_flow hp.toProbe Λ₀ hb hγ).integrable
  exact hi.bdd_mul (hΦ.measurable.comp (scalar_measurable Λ₀ hp.meas)).aestronglyMeasurable
    ⟨D,fun ξ => hD _ (hp.scalar_range (Λ₀.density ξ))⟩

theorem SmoothProbe.response_diff (hp : SmoothProbe ψ K M) (Λ₀ : DeFinetti Y I)
    (hb : FirstMoment b) (hγ : VerySoft γ)
    (h₁ : Continuous Φ₁) (h₂ : Continuous Φ₂) (he : 0 ≤ ε)
    (hε : ∀ x ∈ Icc 0 M, ‖Φ₁ x - Φ₂ x‖ ≤ ε) :
    ‖response Λ₀ ψ (full b γ) Φ₁ - response Λ₀ ψ (full b γ) Φ₂‖ ≤ ε * cost b K I := by
  rw [response,response,← integral_sub (hp.response_int Λ₀ hb hγ h₁)
    (hp.response_int Λ₀ hb hγ h₂)]
  have h₀ := (mixed_flow hp.toProbe Λ₀ hb hγ).scale he
  refine (norm_integral_le_of_norm_le h₀.integrable (ae_of_all _ fun ξ => ?_)).trans h₀.le
  rw [← sub_mul,norm_mul]
  exact mul_le_mul_of_nonneg_right (hε _ (hp.scalar_range (Λ₀.density ξ))) (norm_nonneg _)

theorem SmoothProbe.response_add (hp : SmoothProbe ψ K M) (Λ₀ : DeFinetti Y I)
    (hb : FirstMoment b) (hγ : VerySoft γ) (h₁ : Continuous Φ₁) (h₂ : Continuous Φ₂) :
    response Λ₀ ψ (full b γ) (fun x => Φ₁ x + Φ₂ x) =
      response Λ₀ ψ (full b γ) Φ₁ + response Λ₀ ψ (full b γ) Φ₂ := by
  simp only [response,add_mul]
  exact integral_add (hp.response_int Λ₀ hb hγ h₁) (hp.response_int Λ₀ hb hγ h₂)

theorem response_scale (Λ₀ : DeFinetti Y I) (ψ : Velocity → ℝ) (W : Rate)
    (Φ : ℝ → ℝ) (C : ℝ) :
    response Λ₀ ψ W (fun x => C * Φ x) = C * response Λ₀ ψ W Φ := by
  simp only [response,mul_assoc,integral_const_mul]

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
