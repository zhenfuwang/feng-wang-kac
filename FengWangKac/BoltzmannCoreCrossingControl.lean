import FengWangKac.BoltzmannCoreCrossingCore
import FengWangKac.BoltzmannMassCrossingLocal

/-! # Close the stopped ball bounds with only an initial lower bound on a bounded set -/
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
namespace CoreCrossing
open MassCrossing
open KineticBand
open FarDecay
open LogMorrey
open Frozen.Portion
open LocalMass.Interior
variable {B₁ M₁ M₀ a₁ c₁ C₁ Z₁ W₀ W₁ b₂ k₂ N₁ K₁ H₅ τ₁ D₂ : ℝ} {q₀ : ℝ → Velocity → ℝ} {n₂ n₃ k' : ℕ}
open Relaxation
variable {N₂ N₃ U₂ δ₂ ε₂ ε₃ a₂ ι₀ ℓ₂ : ℝ} {n₄ n₅ : ℕ}
open CapMass
variable {q₁ : ℝ → Velocity → ℝ} {U₁ ε₁ c₂ C₂ a₃ L₂ V₁ δ₃ : ℝ}
variable {d₄ d₅ h₄ h₅ χ₀ p₄ K₂ L₁ L₂' G₂ G₁ Q₁ Q₂ A₂ E₂ Z₂ s₁ υ : ℝ}
variable {w₀ : Tuning κ ν₀}
open SharpCooling Partial CriticalStability
variable {j₀ : ℕ} {k₀ : ℝ}
variable {κ₀ κ₁ κ₂ κ₃ γ₂ γ₃ U₃ N₄ d₆ M₂ J₂ η₁ : ℝ} {w₁ : Tuning κ₀ ν₀}
variable {a₄ V₂ U₄ s₂ R₁ Y₃ N₅ κ₄ : ℝ} {n₆ n₇ : ℕ}
open Appendix.Regularized
variable {c₃ A₃ : ℝ}

structure Data (f : Velocity → ℝ) (U c₀ a ε₀ κ : ℝ) (n₁ : ℕ) : Prop where
  core : ∀ v, ‖v‖ ≤ 16 → c₀ ≤ f v
  large : CapMass.Growth f 0 (U-1) κ
  small : ∀ r ∈ Ioc (0:ℝ) a, Light f r κ ε₀ n₁

theorem bounds (h : MassCrossing.Setup b γ₀ γ ν₀ κ U (c₀/4) 1 M a ε₀ V T₀ n₁)
    (hl : S.Limit φ u) (hu : LogSolution b γ q₁ T c C a₁ A L)
    (he : q₁ 0 = f) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : 0 < c₀) (hi : Data f U c₀ a ε₀ κ n₁)
    (ht : T ≤ window b U) (ht' : T ≤ T₀)
    (hm : MomentControl b γ (2*U) N M n₁)
    (hN : moment (2*(n₁+6)) f ≤ N) :
    (∀ s ∈ Icc (0:ℝ) T, CapMass.Growth (q₁ s) 0 U κ ∧
      moment (2*(n₁+6)) (q₁ s) ≤ M ∧ ∀ v, ‖v‖ ≤ 10 → c₀/4 ≤ q₁ s v) ∧
    ∀ s ∈ Ioc (0:ℝ) T, ∀ v, q₁ s v ≤ SharpCooling.upper ν₀ κ V s := by
  have hU : 1 ≤ U := by linarith only [h.coefficient]
  have hi' : ∀ v, ‖v‖ ≤ 16 → c₀ ≤ q₁ 0 v := by rw [he]; exact hi.core
  have hres (t) (ht₁ : t ∈ Icc (0:ℝ) T)
      (hg : ∀ s ∈ Icc (0:ℝ) t, CapMass.Growth (u s) 0 (2*U) 2)
      (s) (hs : s ∈ Icc (0:ℝ) t) : Reservoir (u s) (stock b U (c₀/4) 1) := by
    have hh := fun r hr => CapMass.MorreyData.growth_congr (hg r hr)
      (hl.agreement hu he (Icc_subset_Icc_right ht₁.2 hr))
    have hf := hold (restrict_solution hu ht₁) hb.folded S.soft hU hc hi' (ht₁.2.trans ht) hh
    refine portion ?_ b hU hc
    filter_upwards [hl.agreement hu he (Icc_subset_Icc_right ht₁.2 hs)] with v hv
    exact fun hw => (hf s hs v hw).trans_eq hv.symm
  obtain ⟨hh,hcool⟩ := h.local_from hl hu he hb hi.large hi.small hres ht' hm hN
  have h₂ (s) (hs : s ∈ Icc (0:ℝ) T) : CapMass.Growth (q₁ s) 0 (2*U) 2 := by
    exact fun r hr ha hu' => (weaken (hh s hs).1 hU h.critical.1 r hr ha hu').trans
      (mul_le_mul_of_nonneg_right (by linarith : U ≤ 2*U) (by positivity))
  have hhold := hold hu hb.folded S.soft hU hc hi' ht h₂
  exact ⟨fun s hs => ⟨(hh s hs).1,(hh s hs).2,hhold s hs⟩,hcool⟩

end CoreCrossing
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
