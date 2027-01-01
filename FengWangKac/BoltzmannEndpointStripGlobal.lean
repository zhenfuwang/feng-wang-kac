import FengWangKac.BoltzmannEndpointStripEquation

/-! # Pointwise Boltzmann evolution outside one closed null set of times -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace EndpointStrip
open LocalMass LocalMass.Interior LocalMass.Interior.Bootstrap
open LocalMass.Interior.Bootstrap.Flow
open Partial Partial.Smoothing
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {X Y : ℝ}

theorem holder (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hu : ν₀ < 1/2) (hγ : γ = -2-2*ν₀)
    (hr : r ∈ smoothTimes u) : LocalHolder (solution u r) (1/2) := by
  obtain ⟨s,τ,_,ha,hs⟩ := equation hl hb hu hγ hr
  intro X hX
  obtain ⟨m,hm,K,hK,h,_⟩ := hs X hX
  refine ⟨K,hK,fun x hx => ⟨hm.le.trans (h.bounds _ ha x hx).1.1,(h.bounds _ ha x hx).1.2⟩,?_⟩
  intro x hx y hy
  have hh := (h.continuity r ha r ha x hx y hy).1
  rwa [sub_self,abs_zero,add_zero] at hh

theorem bounded (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hu : ν₀ < 1/2) (hγ : γ = -2-2*ν₀)
    {E : Set ℝ} (hE : IsCompact E) (he : E ⊆ smoothTimes u) :
    ∃ M > (0:ℝ), ∀ r ∈ E, ∀ x, solution u r x ≤ M := by
  obtain ⟨M,hM,hh⟩ := WeightedEndpoint.compact_bound hE he
  refine ⟨M,hM,fun r hr => continuous_le_of_ae
    ((holder hl hb hu hγ (he hr)).continuous (by norm_num)) ?_⟩
  filter_upwards [hh r hr,Raw.version_ae (hl.density r (he hr).1.le)] with x hx he'
  exact he'.trans_le hx

/-- The exceptional set is intrinsic to the limiting densities. Both the
regular time set and the local time intervals work for every velocity. -/
theorem common_regular_set (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (he : γ+2*ν₀ = -2) :
    let g := solution u
    IsClosed (singular u) ∧ volume (singular u) = 0 ∧ IsOpen (smoothTimes u) ∧
      (∀ t ≥ (0:ℝ), g t =ᵐ[volume] u t ∧ Density (g t)) ∧
      (∀ E : Set ℝ, IsCompact E → E ⊆ smoothTimes u →
        ∃ M > (0:ℝ), ∀ t ∈ E, ∀ x, g t x ≤ M) ∧
      ∀ r ∈ smoothTimes u, PositiveDensity (g r) ∧ LocalHolder (g r) (1/2) ∧
        (∀ x, Raw.Absolute b γ (g r) x ∧
          HasDerivAt (fun s => g s x) (Boltzmann.Q (full b γ) (g r) (g r) x) r) ∧
        ∃ s τ, 0 ≤ s ∧ r ∈ Ioo s τ ∧ SolvesOn b γ ν₀ g s τ := by
  intro g
  have hu : ν₀ < 1/2 := by linarith only [he,S.soft.1]
  have hγ : γ = -2-2*ν₀ := by linarith only [he]
  refine ⟨WeightedEndpoint.singular_closed hl hb,WeightedEndpoint.singular_null hl hb he,
    WeightedEndpoint.regular_open _,fun _ ht => ⟨Raw.version_ae (hl.density _ ht),
      Raw.version_density (hl.density _ ht)⟩,fun _ => bounded hl hb hu hγ,?_⟩
  intro r hr
  have h := pointwise hl hb hu hγ hr
  exact ⟨⟨fun x => (h x).1,(Raw.version_density (hl.density r hr.1.le)).mass⟩,
    holder hl hb hu hγ hr,fun x => (h x).2,equation hl hb hu hγ hr⟩

end EndpointStrip
end FengWangKac.Boltzmann.Continuation.Viscosity
