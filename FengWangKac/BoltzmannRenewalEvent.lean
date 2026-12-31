import FengWangKac.BoltzmannRenewalCeiling

/-! # Comparison at all later times with the entropy level of a viscosity slice -/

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

def loss (Z : ∀ n, ℝ → State n) (g : Velocity → ℝ) (s q : ℝ) (n : ℕ) :=
  (normalizedEntropy (Z n s) (tensorDensity g) + (n:ℝ)⁻¹)/q + exp (-(n:ℝ)*q)

theorem evolve_later (hf : LogSlice f c C a A L) (hb : b.Folded) (hγ : VerySoft γ)
    (hn : 2 ≤ n) (hs : 0 ≤ s) (ht : s ≤ t) :
    evolution hn hb hγ.nonpos (t-s) (particles hf hb hγ n s) = particles hf hb hγ n t := by
  simp only [particles,dif_pos hn,GaussianDatum.solution]
  rw [← ParticleFI.compose hn hb hγ.nonpos (sub_nonneg.mpr ht) hs,sub_add_cancel]

theorem transfer (hf : LogSlice f c C a A L) (hb : b.Folded) (hγ : VerySoft γ)
    (hn : 2 ≤ n) (hs : 0 ≤ s) (ht : s ≤ t) (D : Set (Configuration n)) (R : ℝ) :
    (∫ V in D, particles hf hb hγ n t V) ≤ (∫ V in D, ceiling R V) +
      ∫ V, max (particles hf hb hγ n s V - ceiling R V) 0 := by
  have ha : 0 < (1:ℝ)/(2*1) := by norm_num
  let B := exp R * thermalScale 1
  have hr : 0 ≤ B := mul_nonneg (exp_pos _).le (thermalScale_pos zero_lt_one).le
  have he : ⇑(upper n B ha) =ᵐ[volume] ceiling R := by
    rw [ceiling_profile]
    exact upper_ae _ _ _
  have hy : 0 ≤ upper n B ha := by
    apply (Lp.coeFn_nonneg _).mp
    filter_upwards [upper_ae n B ha] with V hv
    exact (profile_nonneg hr _ V).trans_eq hv.symm
  have hu := LongTime.law hf hb hγ hn hs
  have hv := LongTime.law hf hb hγ hn (hs.trans ht)
  have hx : 0 ≤ particles hf hb hγ n s :=
    (Lp.coeFn_nonneg _).mp (hu.bounds.mono fun _ h => h.1)
  have h := event_order hn hb hγ.nonpos (sub_nonneg.mpr ht) hx hy hu.integrable
    (upper_envelope _ _ _) (by rw [evolve_later hf hb hγ hn hs ht]; exact hv.integrable)
    (by rw [evolve_later hf hb hγ hn hs ht]; exact hv.mass.trans hu.mass.symm) D
  rw [evolve_later hf hb hγ hn hs ht] at h
  refine h.trans (add_le_add (integral_congr_ae (ae_restrict_of_ae he)).le ?_)
  refine (integral_congr_ae ?_).le
  filter_upwards [he] with V hv
  rw [hv]

theorem event (hl : S.Limit φ u₀) (hf : Appendix.Datum f C a L) (hb : b.Folded)
    (hγ : VerySoft γ) (hn : 2 ≤ n) (hs : 0 ≤ s) (ht : s ≤ t)
    (h : Tilt (version S φ s) δ r q) (D : Set (Configuration n)) :
    (∫ V in D, particles hf.slice hb hγ n t V) ≤
      (∫ V in D, ceiling (initialCost (version S φ s)+δ) V) +
      loss (particles hf.slice hb hγ) (version S φ s) s q n :=
  (transfer hf.slice hb hγ hn hs ht D _).trans (add_le_add le_rfl
    (h.integrated (version_density hl hs) (by exact_mod_cast (show 0 < n by omega))
      (CompactChaos.finite hl hf hb hγ hn hs)))

end Renewal
end FengWangKac.Boltzmann
