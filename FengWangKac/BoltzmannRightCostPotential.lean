import FengWangKac.BoltzmannRightCostClock
import FengWangKac.BoltzmannRightCostGrowth
import FengWangKac.BoltzmannRightCostProbe

/-! # One-sided regularity in terms of the density alone -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace RightCost
open MassTime
open RightPeak CapMass LocalMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ₀ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
open Partial Comparison
variable {b' : Angular} {γ₂ τ₁ Y₀ Z₀ j₀ : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {F₁ G₁ : Ω → ℝ}
variable {p₁ p₂ α₁ θ₁ J₁ K₁ M₁ q₁ h δ₁ z₁ z₂ : ℝ} {Z₁ : ℝ → ℝ}
variable {χ η₁ a₁ ℓ z₀' X₁ J₂ θ₂ ι₁ ι₂ P₁ : ℝ} {ξ₁ : Velocity}
open Partial.Smoothing
variable {P₂ : RightPeak.Powers γ ν₀ A}
variable {P₃ : ℕ → ℝ} {d₂ b₁ V W₁ E Q Y₁ K₂ L₀ L₁ : ℝ}
variable {F₂ : ℝ → ℝ} {z₂ β₁' σ₁' γ₃ : ℝ}

def Test (u : ℝ → Velocity → ℝ) (A ν₀ s : ℝ) : Prop :=
  ∃ δ ∈ Ioc (0:ℝ) 1, ∃ α ≥ (0:ℝ), A < δ+ν₀*α ∧
    ∃ T > s, ∃ B > (0:ℝ), ∃ K > (0:ℝ), ∃ Z : ℝ → ℝ, Clock Z s T α B ∧
      ∀ᵐ t ∂volume.restrict (Ioc s T), ∀ x, Expected volume (weightedMass (u t) x δ) (Z t*K)

theorem Test.gain (h : Test u (-γ-2) ν₀ s) (hl : S.Limit φ u)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hc : γ+ν₀ < -2) (hs : 0 ≤ s) :
    ∃ j > -(γ+ν₀), ∃ K, Growth (u s) 0 K j := by
  obtain ⟨δ,hδ,α,ha,he,T,hT,B,hB,K,hK,Z,hZ,h⟩ := h
  have hw : Watch u s T δ α (B*(K*(6*exp 1))) := by
    refine hZ.watch (by positivity) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc,h] with t ht hh
    intro w R hr
    exact (average_bound (hl.density _ (hs.trans ht.1.le)) hr.1 hδ (hh w)).trans_eq (by ring)
  exact hw.gain hl hb hc hs hT ha (by positivity) he

theorem obstruction (hl : S.Limit φ u) (hf : Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Fisher.SphereGap (unfolded b) Λ)
    (hd : γ^2 ≤ 4*Λ) (hc : γ+ν₀ < -2)
    (ht : FiniteLife b γ f T) : ¬ Test u (-γ-2) ν₀ T := by
  intro h
  obtain ⟨j,hj,K,hK⟩ := h.gain hl hb hc ht.1.le
  obtain ⟨n,_,hn⟩ := CapMass.critical_obstruction hl hf hb hg hd rfl
    (by linarith : 2 ≤ -(γ+ν₀)) ht
  exact hn (hK.trace hl ht.1.le (by linarith) hj n)

theorem regular (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (he : -2 < γ+2*ν₀) (ht : 0 < T)
    (h : Test u (-γ-2) ν₀ T) : T ∈ smoothTimes u := by
  obtain ⟨n,hn⟩ := SliceBound.admissible S hb hc
  rw [SliceBound.regular_iff hl hb hc he ht,SliceBound.height_power hl hb rfl
    (by linarith : 2 ≤ -(γ+ν₀)) hn ht (SliceBound.nonpersistent S φ hb hc he T)]
  exact h.gain hl hb hc ht.le

end RightCost
end FengWangKac.Boltzmann.Continuation.Viscosity
