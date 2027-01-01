import FengWangKac.BoltzmannWeightedEndpointRegular
import FengWangKac.BoltzmannHSUmInitial

/-! # Closed exceptional sets and simultaneous velocity bounds on compact regular intervals -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ} {e e' : Direction} {b₁ b₂ b' : Angular}
variable {ν₁ ν₂ D₁ D₂ l₁ l₂ : ℝ} {β₁ β₂ : ℝ → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ}
variable {φ : ℕ → ℕ} {ψ : Velocity → ℝ}
namespace WeightedEndpoint

open Fisher Fisher.PowerWeight
open Appendix.ClassicalUpgrade
open Fisher.LocalCap
open Fisher.LocalCap.Nested.Endpoint.Polynomial
open PolynomialLimit
variable {x : Velocity}
variable {S : Scheme b γ f}
variable (j₀ : ℕ)

open Partial Partial.Smoothing Metric

theorem regular_open (u : ℝ → Velocity → ℝ) : IsOpen (smoothTimes u) := by
  apply isOpen_iff_mem_nhds.mpr
  intro t ht
  have hp : 0 < t := ht.1
  obtain ⟨r,hr,M,hM,h⟩ := (Superlevel.regular_def hp).mp ht
  refine mem_of_superset (inter_mem (isOpen_Ioi.mem_nhds (mem_Ioi.mpr hp))
    (ball_mem_nhds t hr)) ?_
  rintro s ⟨hs,hs'⟩
  obtain ⟨δ,hδ,he⟩ := Metric.isOpen_iff.mp isOpen_ball s hs'
  exact (Superlevel.regular_def hs).mpr ⟨δ,hδ,M,hM,fun _ hx => h _ (he hx)⟩

theorem singular_separated (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D) :
    ∃ T > (0:ℝ), singular u ⊆ Ici T := by
  obtain ⟨M,hM,T,hT,h⟩ := scheme_initial hb S
  refine ⟨T,hT,?_⟩
  intro t ht
  change T ≤ t
  by_contra! hh
  obtain ⟨δ,hδ,he⟩ := Metric.isOpen_iff.mp isOpen_Ioo t (show t ∈ Ioo 0 T from ⟨ht.1,hh⟩)
  apply ht.2
  refine ⟨δ,hδ,M,hM,?_⟩
  intro s hs
  have h₁ := Ioo_subset_Icc_self (he hs)
  filter_upwards [hl.pointwise s h₁.1] with v hv
  exact le_of_tendsto' hv fun n => h (φ n) s h₁ v

theorem singular_closed (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D) :
    IsClosed (singular u) := by
  obtain ⟨T,hT,hs⟩ := singular_separated hl hb
  rw [show singular u = Ici T \ smoothTimes u by
    ext t
    exact ⟨fun ht => ⟨hs ht,fun h => h.2 ht⟩, fun ht =>
      of_not_not fun hn => ht.2 ⟨hT.trans_le ht.1,hn⟩⟩]
  exact isClosed_Ici.sdiff (regular_open _)

theorem compact_bound {E : Set ℝ} (hc : IsCompact E) (he : E ⊆ smoothTimes u) :
    ∃ M > (0:ℝ), ∀ t ∈ E, ∀ᵐ v, u t v ≤ M := by
  classical
  have h (t : E) : LocallyBounded u t.1 :=
    (Superlevel.regular_def (he t.property).1).mp (he t.property)
  choose r hr K hK hk using h
  obtain ⟨I,hi⟩ := hc.elim_finite_subcover (fun t : E => ball t.1 (r t))
    (fun _ => isOpen_ball) (fun t ht => mem_iUnion.mpr
      ⟨⟨t,ht⟩,mem_ball_self (hr _)⟩)
  have hp : 0 ≤ ∑ i ∈ I, K i := Finset.sum_nonneg (fun i _ => (hK i).le)
  refine ⟨1+∑ i ∈ I, K i,by positivity,fun t ht => ?_⟩
  obtain ⟨i,hi',hh⟩ := mem_iUnion₂.mp (hi ht)
  exact (hk i t hh).mono fun _ hv => hv.trans ((Finset.single_le_sum
    (f := K) (fun i _ => (hK i).le) hi').trans (le_add_of_nonneg_left zero_le_one))

end WeightedEndpoint
end Continuation.Viscosity
end FengWangKac.Boltzmann
