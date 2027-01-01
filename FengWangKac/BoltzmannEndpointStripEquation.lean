import FengWangKac.BoltzmannEndpointStripHolder
import FengWangKac.BoltzmannWeightedEndpointRegular

/-! # A common open set of pointwise solvability for every incoming velocity -/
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

def solution (u : ℝ → Velocity → ℝ) (s : ℝ) := Raw.version (u s)

def SolvesOn (b : Angular) (γ ν₀ : ℝ) (g : ℝ → Velocity → ℝ) (s τ : ℝ) :=
  ∀ X ≥ (0:ℝ), ∃ m > (0:ℝ), ∃ K ≥ (1:ℝ),
    Cylinder g (fun a => Boltzmann.Q (full b γ) (g a) (g a)) X ν₀ (1/2) m K s τ ∧
    ∀ z ∈ Ioo s τ, ∀ x, ‖x‖ ≤ X → Raw.Absolute b γ (g z) x

theorem equation (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hu : ν₀ < 1/2) (hγ : γ = -2-2*ν₀)
    (hr : r ∈ smoothTimes u) :
    ∃ s τ, 0 ≤ s ∧ r ∈ Ioo s τ ∧ SolvesOn b γ ν₀ (solution u) s τ := by
  obtain ⟨s,τ,hs,ha,h⟩ := common hl hb hu hγ hr
  refine ⟨s,τ,hs,ha,?_⟩
  intro X hX
  let q := fun a => Boltzmann.Q (full b γ) (solution u a) (solution u a)
  obtain ⟨C,hC,hp⟩ := h (X+7) (by linarith)
  obtain ⟨m,hm,K,hK,he⟩ := cylinder hl hb hu hγ hX hs (hs.trans (ha.1.trans ha.2).le)
    ⟨hu,le_rfl⟩ hp hC
  have hg (z) (hz : z ∈ Ioo s τ) :
      LocalMass.Controlled (value (u z)) (X+1+2+4) C (1/2) := by
    rw [show X+1+2+4 = X+7 by ring]
    exact control_of_parabolic hp le_rfl (zero_le_one.trans hC) (Ioo_subset_Icc_self hz)
  have h₁ (z) (hz : z ∈ Ioo s τ) (x) (hx : ‖x‖ ≤ X) :
      Raw.version (u z) x = value (u z) x :=
    Raw.at_regular (hl.density z (hs.trans hz.1.le)) (hg z hz) (zero_le_one.trans hC)
      (by norm_num) (by linarith)
  have h₂ (z) (hz : z ∈ Ioo s τ) (x) (hx : ‖x‖ ≤ X) :
      Raw.Absolute b γ (Raw.version (u z)) x ∧ q z x = value (flux b γ (u z)) x := by
    have hh := Raw.agreement hl (hs.trans hz.1.le) hb hu (hg z hz) hC
      (show ‖x‖ < X+1 by linarith)
    exact ⟨hh.1,hh.2.symm⟩
  refine ⟨m,hm,K,hK,⟨?_,?_,?_⟩,fun z hz x hx => (h₂ z hz x hx).1⟩
  · intro z hz x hx
    change solution u z x ∈ Icc m K ∧ |q z x| ≤ K
    simp only [solution,h₁ z hz x hx,(h₂ z hz x hx).2]
    exact he.bounds z hz x hx
  · intro z hz x hx
    change HasDerivAt (fun c => Raw.version (u c) x) (q z x) z
    rw [(h₂ z hz x hx).2]
    exact (he.time z hz x hx).congr_of_eventuallyEq
      (by filter_upwards [isOpen_Ioo.mem_nhds hz] with t ht using h₁ t ht x hx)
  intro z hz c hc x hx y hy
  change |Raw.version (u z) x - Raw.version (u c) y| ≤ _ ∧ |q z x - q c y| ≤ _
  simp only [h₁ z hz x hx,h₁ c hc y hy,(h₂ z hz x hx).2,(h₂ c hc y hy).2]
  exact he.continuity z hz c hc x hx y hy

theorem pointwise (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hu : ν₀ < 1/2) (hγ : γ = -2-2*ν₀)
    (hr : r ∈ smoothTimes u) (x : Velocity) :
    0 < solution u r x ∧ Raw.Absolute b γ (solution u r) x ∧
      HasDerivAt (fun s => solution u s x)
        (Boltzmann.Q (full b γ) (solution u r) (solution u r) x) r := by
  obtain ⟨s,τ,_,ha,hs⟩ := equation hl hb hu hγ hr
  obtain ⟨m,hm,_,_,hK,hA⟩ := hs ‖x‖ (norm_nonneg _)
  exact ⟨hm.trans_le (hK.bounds _ ha _ le_rfl).1.1,hA _ ha _ le_rfl,hK.time _ ha _ le_rfl⟩

end EndpointStrip
end FengWangKac.Boltzmann.Continuation.Viscosity
