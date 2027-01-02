import FengWangKac.BoltzmannFisherRateGlobal
import FengWangKac.BoltzmannRibbonPatchWeakCriterion

/-! # Local time distribution tests with radius and height fixed independently -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace LocalMass.Kato.InteriorTrace
open Frozen Fisher.LocalCap

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {Q N₀ R₀' H₀ θ₀' ξ₀ V E E₀ F₁ G₀ U₀ : ℝ}
variable {j q θ₀ c₀ C₀ η₀ r₀ δ₀ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {L₀ A₁ J₀ Y₀ H₁ H₂ H₃ δ₁ : ℝ}
namespace MixedDensity
open LocalMass.Interior CriticalBand CapMass
open RibbonPatch Superlevel FisherRate

/-- Superlevel volume is tested at a single radius and density height.
Centers are free to depend on time. -/
def above (u : ℝ → Velocity → ℝ) (s T P R M B : ℝ) :=
  {t ∈ Ioo s T | ∃ x : Velocity,
    B < M^P*volume.real (closedBall x R ∩ {v | M < u t v})}

def layers (u : ℝ → Velocity → ℝ) (s T R M B : ℝ) :=
  {t ∈ Ioo s T | ∃ x : Velocity, B < excessOn (u t) x R M}

/-- Here q acts on the p-th power of the weak space quasi-norm. -/
def Distribution (u : ℝ → Velocity → ℝ) (s T P α q X : ℝ) :=
  ∀ R > (0:ℝ), ∀ M > (0:ℝ), ∀ A > (0:ℝ),
    A^q * volume.real (above u s T P R M (A*R^α)) ≤ X

def Tail (u : ℝ → Velocity → ℝ) (s T P α q X : ℝ) :=
  ∀ R > (0:ℝ), ∀ M > (0:ℝ), ∀ A > (0:ℝ),
    A^q * volume.real (layers u s T R M (A*R^α*M^(1-P))) ≤ X

theorem geometric_union {F' : ℕ → Set ℝ} {E' : Set ℝ}
    (h : E' ⊆ ⋃ n, F' n) (he : ∀ n, F' n ⊆ Ioo s T)
    (ha : 0 ≤ a) (hρ : ρ ∈ Ico (0:ℝ) 1)
    (hF : ∀ n, volume.real (F' n) ≤ a*ρ^n) :
    volume.real E' ≤ a*(1-ρ)⁻¹ := by
  have hs := (hasSum_geometric_of_lt_one hρ.1 hρ.2).mul_left a
  have ht : volume E' ≤ ENNReal.ofReal (a*(1-ρ)⁻¹) := by
    refine ((measure_mono h).trans (measure_iUnion_le F')).trans ?_
    rw [← hs.tsum_eq,ENNReal.ofReal_tsum_of_nonneg
      (fun n => mul_nonneg ha (pow_nonneg hρ.1 n)) hs.summable]
    refine ENNReal.tsum_le_tsum fun n => ?_
    have h₁ := ENNReal.ofReal_le_ofReal (hF n)
    rwa [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top_of_subset (he n)
      measure_Ioo_lt_top.ne)] at h₁
  exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg ha (inv_nonneg.mpr (sub_nonneg.mpr hρ.2.le))) ht

end MixedDensity
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
