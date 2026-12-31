import FengWangKac.BoltzmannRenewalEvent

/-! # Vanishing empirical tail probability after an entropy-chaotic time -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Renewal
open EntropySupport
open MeasureTheory
open scoped ENNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type} {Ω : Type} [MeasurableSpace Ω]
variable {K L M T R C D ε η δ r s t u : ℝ} {y z v w : E}


open Transport Continuation Continuation.Viscosity Continuation.Viscosity.Comparison
open Fisher KacFisherPropagation ParticleFI ParticleFI.Marginal Sums
open Appendix Appendix.ClassicalUpgrade

variable {k n : ℕ} {γ I J a c Λ l ν₀ : ℝ} {b : Angular} {β : ℝ → ℝ}
variable {f g h ψ : Velocity → ℝ} {p : Pair}
variable {U : ∀ k, ℝ → Configuration k → ℝ}
variable {Z : ∀ n, ℝ → State n} {φ : ℕ → ℕ} {u₀ : ℝ → Velocity → ℝ}
variable {S : Scheme b γ f} {B : Mixture b γ f I U}

variable {a₀ : Control} {p₀ : Observable}
variable {P : Fin k → Observable} {c₀ : Fin k → ℝ}

variable {A₁ : ∀ k, Configuration k → ℝ}
variable {μ₁ : DeFinetti A₁ I}

variable {a₁ : ℝ → Control} {P₁ : ℕ → Observable}
variable {a₂ : ℕ → ℝ → Control} {W₀ : Dynamics b γ}

variable {μ : Measure Ω} {A₂ : ℕ → Ω → ℝ}
open TopologicalSpace Metric

variable {A : ℕ → Control}
variable {a₃ : ℝ → Control}

variable {a₄ : ℝ → Velocity → ℝ} {J₀ : ℝ → ℝ}

variable {H₀ : Realization b γ f P₁ T u K L a₂ a₄ J₀} {W : Dynamics b γ}

variable {σ : ℕ → ℕ} {p₁ : Observable}
variable {g₁ g₂ : ℝ → Velocity → ℝ} {v₀ w₀ x₀ : Velocity}
variable {R₀ I₀ M₀ L₀ D₀ K₀ c₁ A₀ Q r₀ s₀ : ℝ}
open Fisher.Temporal JointEntropyPair Sharp LongTime
variable {H₁ F G A B₁ ρ d αθ ζ c₀ : ℝ} {e₀ : Event} {e : Direction}
variable {v₁ v₂ w₁ w₂ x₁ y₁ : Velocity}
variable {x₂ y₂ z₂ : State n} {V : Configuration n} {D₁ : Set (Configuration n)}
variable {F₂ G₂ H₂ : Configuration n → ℝ} {E₀ : Set Velocity}
variable {ℓ : ℝ} {ξ : Velocity → ℝ}
variable {q N x y z ξ₁ : ℝ}
variable {v₃ : ℝ → Velocity → ℝ}
open Continuation.Partial.Smoothing

theorem loss_limit (hp : CompactChaos.Point Z v₃ s) (hq : 0 < q) :
    Tendsto (loss Z (v₃ s) s q) atTop (𝓝 0) := by
  have he : Tendsto (fun n : ℕ => exp (-(n:ℝ)*q)) atTop (𝓝 0) := by
    simp only [neg_mul]
    exact Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hq))
  have hh : Tendsto (fun n => normalizedEntropy (Z n s) (tensorDensity (v₃ s))) atTop (𝓝 0) := hp
  simpa only [zero_add,zero_div] using
    (((hh.add (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop).div_const q).add he)

theorem empirical_tail (hl : S.Limit φ u₀) (hf : Appendix.Datum f C a L) (hb : b.Folded)
    (hγ : VerySoft γ) (hs : 0 ≤ s) (ht : s ≤ t)
    (hp : CompactChaos.Point (particles hf.slice hb hγ) u₀ s) (p : Observable)
    (hd : 0 < δ) :
    ∃ E : ℕ → ℝ, Tendsto E atTop (𝓝 0) ∧ ∀ n, 2 ≤ n →
      (∫ V in high (version S φ s) p δ n, particles hf.slice hb hγ n t V) ≤ E n := by
  obtain ⟨r,q,h⟩ := slice_tilt hl hf hs hd
  have he : Tendsto (fun n : ℕ => exp (-(n:ℝ)*δ)) atTop (𝓝 0) := by
    simp only [neg_mul]
    exact Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hd))
  have hv := (CompactChaos.point_ae hl hs).mp hp
  have hm := he.add (loss_limit hv h.rate)
  rw [add_zero] at hm
  refine ⟨_,hm,fun n hn => ?_⟩
  exact (event hl hf hb hγ hn hs ht h _).trans (add_le_add (high_gaussian _ _ _ _) le_rfl)

end Renewal
end FengWangKac.Boltzmann
