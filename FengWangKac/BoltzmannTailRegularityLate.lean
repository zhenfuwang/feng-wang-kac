import FengWangKac.BoltzmannTailRegularityStability
import FengWangKac.BoltzmannWeightedEndpointClosed

/-! # Eventual boundedness and compactness of the exceptional set for all supercritical powers -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace TailRegularity
open LocalMass LocalMass.Interior LocalMass.Interior.Bootstrap
open LocalMass.Interior.Bootstrap.Flow
open Appendix.ClassicalUpgrade hiding sample
open CapMass
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {X Y : ℝ}
variable {k : ℕ} {j κ c₀ : ℝ} {H N Z G E P Q p q θ ξ α₀ β₀ δ₀ : ℝ}
variable {h y z x₁ v₁ w₁ : Velocity} {J J' : Spin} {ψ χ : Velocity → ℝ}
variable {F : Spin × Velocity → ℝ} {U : Velocity → ℝ} {A₀ : Spin → ℝ}
variable {e e' σ : Direction} {L₀ V W : Frame} {H₀ : Velocity → ℝ}
open Partial Partial.Smoothing

theorem near_equilibrium (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ ≤ -2) (hτ : 0 < τ) :
    ∃ ε > (0:ℝ), ∃ d > (0:ℝ), ∃ M > (0:ℝ), ∀ T ≥ τ,
      velocityL1 (u T) (equilibriumDensity f) ≤ ε →
      0 ≤ T-d ∧ ∀ t ∈ Icc (T-d) (T+d), ∀ᵐ v ∂volume, u t v ≤ M := by
  have hf := thermal_density S.heat (bulk f)
  have hg : Density (equilibriumDensity f) := ⟨(continuous_thermal _ _).measurable,
    fun v => (hf.pos v).le,hf.integrable,hf.mass⟩
  have hm : ∀ᵐ v, equilibriumDensity f v ≤ thermalScale (heat f) :=
    ae_of_all _ fun v => (le_abs_self _).trans (thermal_bound S.heat _ _)
  obtain ⟨ε,hε,d,hd,M,hM,h⟩ := near_bounded hl hb hc hτ (thermalScale_pos S.heat).le
  exact ⟨ε,hε,d,hd,M,hM,fun T hT => h T hT _ hg hm⟩

/-- Any viscosity limit is uniformly bounded after a finite time. This conclusion
uses no inequality between the supercriticality gap and the angular exponent. -/
theorem eventual (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ ≤ -2) :
    ∃ T > (0:ℝ), ∃ M > (0:ℝ), ∀ t ≥ T, LocallyBounded u t ∧ ∀ᵐ v, u t v ≤ M := by
  obtain ⟨ε,hε,d,hd,M,hM,h⟩ := near_equilibrium hl hb hc zero_lt_one
  obtain ⟨T,hT⟩ := eventually_atTop.1 ((hl.relaxes hb).2.eventually (ge_mem_nhds hε))
  refine ⟨max T 1,lt_max_of_lt_right zero_lt_one,M,hM,fun t ht => ?_⟩
  have hh := (h t ((le_max_right _ _).trans ht) (hT t ((le_max_left _ _).trans ht))).2
  exact ⟨regular hd hM hh,hh t ⟨sub_le_self _ hd.le,le_add_of_nonneg_right hd.le⟩⟩

theorem compact (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ ≤ -2) : IsCompact (singular u) := by
  obtain ⟨T,_,_,_,h⟩ := eventual hl hb hc
  refine isCompact_Icc.of_isClosed_subset (WeightedEndpoint.singular_closed hl hb)
    (show singular u ⊆ Icc 0 T from fun t ht => ?_)
  exact ⟨ht.1.le,le_of_not_ge fun h' => ht.2 (h t h').1⟩

end TailRegularity
end FengWangKac.Boltzmann.Continuation.Viscosity
