import FengWangKac.BoltzmannEntropySupportChaos

/-! # A positive Renyi tilt at an arbitrary viscosity slice with asymptotically sharp slope -/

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

structure Tilt (g : Velocity → ℝ) (δ r q : ℝ) : Prop where
  positive : 0 < r
  rate : 0 < q
  finite : Integrable (renyiIntegrand r g EntropySupport.reference)
  moment : 0 < renyiMoment r g EntropySupport.reference
  budget : q-r*(initialCost g+δ-q) + log (renyiMoment r g EntropySupport.reference) ≤ -q

theorem exists_tilt (hg : PositiveDensity g) (hd : 0 < δ) (ha : 0 < a)
    (hi : Integrable (renyiIntegrand a g EntropySupport.reference)) :
    ∃ r q, Tilt g δ r q := by
  obtain ⟨K,hK,hh⟩ := quadratic_moment hg reference_density ha hi
  obtain ⟨η,hη,hη'⟩ := Metric.eventually_nhds_iff.mp hh
  obtain ⟨r,hr,hrr⟩ := exists_between
    (lt_min (lt_min zero_lt_one (by positivity : 0 < δ/(4*K))) hη)
  have hu := ((le_min_iff.mp (le_min_iff.mp hrr.le).1).1)
  have hv := ((le_min_iff.mp (le_min_iff.mp hrr.le).1).2)
  obtain ⟨hw,hm,he⟩ := hη' (y := r)
    (by rw [Real.dist_eq,sub_zero,abs_of_pos hr]; exact (lt_min_iff.mp hrr).2)
  have hq : 0 < r*δ/4 := by positivity
  refine ⟨r,r*δ/4,hr,hq,hw,hm,?_⟩
  have h₁ := mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity : 0 < 4*K)).mp hv) hr.le
  have h₂ := mul_le_mul_of_nonneg_right hu hq.le
  change _ - _ * (velocityEntropy g EntropySupport.reference + δ - _) + _ ≤ _
  linarith only [(abs_le.mp he).2,h₁,h₂]

theorem slice_tilt (hl : S.Limit φ u₀) (hf : Appendix.Datum f C a L) (hs : 0 ≤ s)
    (hd : 0 < δ) : ∃ r q, Tilt (version S φ s) δ r q := by
  have hv := version_limit hl
  obtain ⟨a,ha,_,_,hh⟩ := CompactChaos.exponential hv hf hs
  obtain ⟨_,_,_,_,hg⟩ := thermal_stationary zero_lt_one (0:Velocity)
  obtain ⟨r,hr,hi⟩ := CompactChaos.tilt (version_density hl hs) reference_density
    (LongTime.floor_of_bounds hg.bounds) ha
    (hh s (right_mem_Icc.mpr hs)).integrable (hv.cubic hs).integrable
  exact exists_tilt (version_density hl hs) hd hr hi

end Renewal
end FengWangKac.Boltzmann
