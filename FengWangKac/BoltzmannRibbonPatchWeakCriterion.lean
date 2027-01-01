import FengWangKac.BoltzmannRibbonPatchGlobal
import FengWangKac.BoltzmannRibbonPatchBound

/-! # Characterization by critical weak Morrey bounds above one third of the trace exponent -/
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
namespace RibbonPatch
open LocalMass.Interior CriticalBand Packets Sharp.Rosenthal
variable {e₁' e₂' : Direction} {I₁ I₂ : Set ℝ} {S₁ : Set Direction}
variable {η₁ η₂ D₁ D₂ N₁ N₂ P₂ X₂ W₂ U₂ μ₂ q₁ q₂ s₁ s₂ r₂ r₃ a₂ a₃ b₁' c₁ c₂ e₂ e₄ : ℝ}

def LocalWeak (u : ℝ → Velocity → ℝ) (T P α : ℝ) :=
  ∃ s ∈ Ico (0:ℝ) T, ∃ X ≥ (0:ℝ),
    ∀ᵐ t ∂volume.restrict (Ioc s T), WeakBalls (u t) P α X

theorem weak_iff (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (ht : 0 < T)
    (ha : 3-(3+γ+ν₀)*P ∈ Ico (0:ℝ) 2) :
    LocalWeak u T P (3-(3+γ+ν₀)*P) ↔ Partial.LocallyBounded u T := by
  have hp : 1 < P := by
    have h : 0 < 3+γ+ν₀ := by linarith [S.soft.1,hb.exponent.1]
    by_contra! h'
    linarith only [mul_le_of_le_one_right h.le h',ha.2,hc]
  constructor
  · rintro ⟨s,hs,X,hX,h⟩
    have he : 3-(3+γ+ν₀)*P + (-γ-ν₀-3)*(1-P) = -γ-ν₀ := by ring
    exact (of_weak_balls he ha.2 hp hX hl hs.1 h).regular hl hb hc hs.1 hs.2
  rintro ⟨d,hd,M,hM,h⟩
  let s := max 0 (T-d/2)
  have hs : s ∈ Ico (0:ℝ) T := ⟨le_max_left _ _,max_lt ht (by linarith)⟩
  refine ⟨s,hs,max (M^P*(π*4/3)) (M^(P-1)),by positivity,?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht'
  refine weak_balls_of_bound (hl.density t (hs.1.trans ht'.1.le)) (h t ?_) hM hp ha
  rw [mem_ball,Real.dist_eq,abs_lt]
  constructor <;> linarith only [hd,(le_max_right _ _).trans_lt ht'.1,ht'.2]

end RibbonPatch
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
