import FengWangKac.BoltzmannHSLxgTransport

/-! # Mean convergence for any conserved scalar observable on a growing sample -/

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

theorem sample_convergence (h : LogSlice f₀ c C₀ a A₀ L) (hδ : 0 < δ)
    (hε : 0 < ε) (M : ℝ) (hp : QuadraticTest φ₀ B) (ht : TotalTest φ₀) :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, ∀ (F : Configuration n → ℝ) (C a : ℝ),
      ParticleLaw f₀ C a F → momentCost δ M F →
      ∀ ι : Fin k ↪ Fin n,
        Expected (ParticleFisher.law F)
          (fun V => |sampleMean φ₀ (V ∘ ι) - testCenter φ₀ f₀|) ε := by
  let η := ε/4
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨K,hK,hh⟩ := sample_replacement hδ hη M hp
  let Q := (∫ v, (φ₀ v - testCenter φ₀ f₀)^2 ∂velocityLaw f₀) / η
  have hQ : 0 ≤ Q := div_nonneg (integral_nonneg (fun _ => sq_nonneg _)) hη.le
  have h₁ : Tendsto (fun k : ℕ => (K+Q) / k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [h₁.eventually (gt_mem_nhds (half_pos hε)),eventually_gt_atTop 0]
    with k hk hkp n F C a hF hM ι
  have hkn : k ≤ n := by simpa using Fintype.card_le_of_injective ι ι.injective
  have hkt : 0 < (k:ℝ) := by exact_mod_cast hkp
  have hnt := hkt.trans_le (Nat.cast_le.mpr hkn)
  have h₂ := hh hF hM hkt ι
  have h₃ := total_error h hp ht hF hnt hη
  have h₄ : η + K/k + (η + Q/n) ≤ ε := by
    rw [add_div] at hk
    have hd := div_le_div_of_nonneg_left hQ hkt (Nat.cast_le.mpr hkn)
    unfold η
    linarith only [hk,hd]
  refine ((h₂.add h₃).trans h₄).mono ?_ (fun _ => abs_nonneg _)
    (fun _ => abs_sub_le _ _ _)
  have hm : Measurable (fun V : Configuration n => V ∘ ι) :=
    measurable_pi_lambda _ fun _ => measurable_pi_apply _
  exact (((sampleMean_meas hp.measurable k).comp hm).sub measurable_const).abs

end Late
end FengWangKac.Boltzmann
