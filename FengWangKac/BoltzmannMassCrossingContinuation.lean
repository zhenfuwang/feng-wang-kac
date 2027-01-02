import FengWangKac.BoltzmannMassCrossingLocal

/-! # Continuation to a common local horizon from positive-time cooling -/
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
namespace MassCrossing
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

theorem exists_path_at (hp : κ₀ < 3) (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hf : Datum f C a₁ L) (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (he : κ = -(γ+ν₀)) (hk : 2 ≤ κ) (hT : 0 < T)
    (h : ∀ ⦃t c C a A L : ℝ⦄ ⦃q : ℝ → Velocity → ℝ⦄, t ∈ Ioc (0:ℝ) T →
      LogSolution b γ q t c C a A L → q 0 = f →
      ∀ v, q t v ≤ SharpCooling.upper ν₀ κ₀ V t) : Solvable b γ f T := by
  rcases Terminal.lifespan hf hb S.soft with h₀|⟨s,hs⟩
  · exact h₀ T hT
  by_cases ht : T < s
  · exact (hs.2 T hT).mpr ht
  have hsT := le_of_not_gt ht
  exfalso
  have hκ : κ < 3 := by linarith only [he,hb.exponent.1,S.soft.1]
  have h₀ := half_pos hs.1
  have h₁ := half_lt_self hs.1
  let X := SharpCooling.upper ν₀ κ₀ V (s/2)
  have hx : 0 ≤ X := le_trans (Real.rpow_nonneg
    (mul_nonneg (half_pos (SharpCooling.power_pos hb.exponent.1 hp)).le h₀.le) _) (le_max_right _ _)
  refine CapMass.no_power hl hf hb hg hd he hk hs hκ _
    (growth_closed hl h₀.le h₁ (K := π*4/3*X) ?_)
  intro t ht
  have ht' := h₀.trans ht.1
  obtain ⟨q,_,_,_,_,_,h₁,hq⟩ := (hs.2 t ht').mpr ht.2
  have hu := h ⟨ht',ht.2.le.trans hsT⟩ hq h₁
  refine CapMass.of_bounded (hl.density t ht'.le) ?_ hx le_rfl
  filter_upwards [hl.agreement hq h₁ (right_mem_Icc.mpr ht'.le)] with v heq
  exact heq.trans_le ((hu v).trans (SharpCooling.upper_anti hb.exponent.1 hp h₀ ht.1.le))

theorem exists_path (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hf : Datum f C a₁ L) (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (he : κ = -(γ+ν₀)) (hk : 2 ≤ κ) (hT : 0 < T)
    (h : ∀ ⦃t c C a A L : ℝ⦄ ⦃q : ℝ → Velocity → ℝ⦄, t ∈ Ioc (0:ℝ) T →
      LogSolution b γ q t c C a A L → q 0 = f →
      ∀ v, q t v ≤ SharpCooling.upper ν₀ κ V t) : Solvable b γ f T :=
  exists_path_at (by linarith only [he,hb.exponent.1,S.soft.1] : κ < 3) hl hb hf hg hd he hk hT h

end MassCrossing
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
