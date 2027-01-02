import FengWangKac.BoltzmannRadialPressureEvolution
import FengWangKac.BoltzmannRadialPressureCones

/-! # A finite critical ball bound characterizes regularity for initially spherical data -/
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
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {L₀ A₁ J₀ P₁ Y₀ b₁ u₀ H₁ H₂ H₃ δ₁ : ℝ}
variable {d₂ d₃ j₁ k₁ μ₁ μ₂ e₁ e₂ e₃ p₁ p₂ p₃ z₁ z₂ r₁ : ℝ}
namespace RadialPressure
open AngularPressure
open LocalMass.Interior CriticalBand CapMass
open RibbonPatch (Wide wide_scales plate)
open Partial Relaxation
variable {Y₁ η₁ D₁ D₂ N₁ N₂ P₂ X₂ W₂ U₂ μ₂ q₁ q₂ s₁ s₂ r₂ r₃ a₂ a₃ b₁' c₁ c₂ e₂ e₄ : ℝ}
variable {Ω : Set Velocity} {e₁' e₂' : Direction} {I₁ I₂ : Set ℝ} {S₁ : Set Direction}
variable {B₁ M₁ M₀ a₁ C₁ Z₁ W₀ W₁ b₂ k₂ K₁ H₅ τ₁ : ℝ} {n₂ n₃ k' : ℕ}
variable {O O₁ O₂ : Orthogonal} {ξ' ζ d' : Direction} {o z' : Velocity}

def MassTest (u : ℝ → Velocity → ℝ) (T κ : ℝ) :=
  ∃ s ∈ Ico (0:ℝ) T, ∃ K ≥ (1:ℝ), ∀ t ∈ Icc s T, Mass (u t) κ K

theorem regular (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (hs : s ∈ Ico (0:ℝ) T)
    (hm : ∀ t ∈ Icc s T, Mass (u t) (-γ-ν₀) K) (h : Uniform u s T) :
    Partial.LocallyBounded u T := by
  have hK := (hm _ (left_mem_Icc.mpr hs.2.le)).bound
  have hh := h.cones (by linarith : 0 < -γ-ν₀) (by linarith [S.soft.1,hb.exponent.1])
    hm hK
  exact (AngularPressure.criterion hl hb hc (hs.1.trans_lt hs.2)).mp ⟨s,hs,K,hK,hm,hh⟩

theorem uniform (hl : S.Limit φ u) (h : Comparable f o 1) (hs : 0 ≤ s) (T : ℝ) :
    Uniform u s T := by
  refine ⟨1,one_pos,?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact ⟨o,symmetry hl h (hs.trans ht.1.le)⟩

theorem criterion (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (ht : 0 < T) (h : Comparable f o 1) :
    MassTest u T (-γ-ν₀) ↔ Partial.LocallyBounded u T := by
  constructor
  · rintro ⟨s,hs,K,_,hm⟩
    exact regular hl hb hc hs hm (uniform hl h hs.1 T)
  intro hh
  obtain ⟨s,hs,K,hK,hm,_⟩ := (AngularPressure.criterion hl hb hc ht).mpr hh
  exact ⟨s,hs,K,hK,hm⟩

theorem radial_iff (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (ht : 0 < T) {ρ' : ℝ → ℝ}
    (h : ∀ᵐ v ∂volume, f v = ρ' ‖v-o‖) :
    MassTest u T (-γ-ν₀) ↔ Partial.LocallyBounded u T :=
  RadialPressure.criterion hl hb hc ht (radial h)

end RadialPressure
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
