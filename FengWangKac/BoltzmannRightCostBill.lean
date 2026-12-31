import FengWangKac.BoltzmannRightCostPotential

/-! # A single right-sided condition on the liminf of center dissipation -/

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

open WeightedPotentials

theorem of_bill (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (hs : 0 ≤ s) (hT : s < T)
    (ha : (-2-γ-ν₀)/ν₀ < α) (hB : 0 < B) (hz : Clock (WeightedPotentials.bill S φ) s T α B) :
    Test u (-γ-2) ν₀ s := by
  have hn := hb.exponent.1
  have hu : ν₀ < 1 := by linarith only [hc,S.soft.1]
  have hp := ((div_lt_iff₀ hn).mp ha)
  have ha' : 0 < α := (div_pos (by linarith only [hc]) hn).trans ha
  obtain ⟨δ,hδ,hd⟩ := exists_between (max_lt hn
    (by linarith only [hp] : -γ-2-ν₀*α < ν₀))
  obtain ⟨hd',he⟩ := max_lt_iff.mp hδ
  obtain ⟨K,hK,hh⟩ := WeightedPotentials.joint hl hb hu T 0 hd' hd
  refine ⟨δ,⟨hd',(hd.trans hu).le⟩,α,ha'.le,by linarith only [he],T,hT,B,hB,K,hK,_,hz,?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_left hs) le_rfl) hh] with t ht hh'
  intro x
  have hw := (WeightedPotentials.mass (hl.density t (hs.trans ht.1.le)) (hh' x)).trans
    (mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le (bill_ge S φ t)
      ((div_lt_one hn).mpr hd).le) hK.le)
  simpa only [pow_zero,one_mul,weightedMass] using hw

def RightBound (S : Scheme b γ f) (φ : ℕ → ℕ) (s ν₀ : ℝ) : Prop :=
  ∃ α > (-2-γ-ν₀)/ν₀, ∃ T > s, ∃ B > (0:ℝ), Clock (WeightedPotentials.bill S φ) s T α B

theorem of_right_bound (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (hs : 0 ≤ s) (h : RightBound S φ s ν₀) :
    Test u (-γ-2) ν₀ s := by
  obtain ⟨_,ha,_,hT,_,hB,h⟩ := h
  exact of_bill hl hb hc hs hT ha hB h

end RightCost
end FengWangKac.Boltzmann.Continuation.Viscosity
