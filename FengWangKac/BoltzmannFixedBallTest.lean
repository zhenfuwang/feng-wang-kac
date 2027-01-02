import FengWangKac.BoltzmannFixedBallSingular

/-! # Two fixed-center regularity tests from stationary intervals -/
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
namespace FixedBall
open Fisher.LocalCap
open LocalMass.Interior CriticalBand CapMass
open RibbonPatch (Wide wide_scales plate)
open Partial Relaxation
variable {Y₁ η₁ D₁ D₂ N₁ N₂ P₂ X₂ W₂ U₂ μ₂ q₁ q₂ s₁ s₂ r₂ r₃ a₂ a₃ b₁' c₁ c₂ e₂ e₄ : ℝ}
variable {Ω : Set Velocity} {e₁' e₂' : Direction} {I₁ I₂ : Set ℝ} {S₁ : Set Direction}
variable {B₁ M₁ M₀ a₁ C₁ Z₁ W₀ W₁ b₂ k₂ K₁ H₅ τ₁ : ℝ} {n₂ n₃ k' : ℕ}
variable {O : Orthogonal} {ζ σ' σ₁' σ₂' : Direction} {o z' : Velocity}
local notation "spd" => Boltzmann.speed
open MixedDensity FisherRate RibbonPatch Superlevel
open RadialPressure (MassTest)
open MassWindows
open CriticalBand.Adaptive (Growth)
open LocalFisher LossWindow Appendix.Regularized

def Over (u : ℝ → Velocity → ℝ) (κ K r : ℝ) (y : Velocity) (s t : ℝ) :=
  ∀ z ∈ Icc s t, K*r^κ/4 < ∫ v in closedBall y (reach*r), u z v

def Intrinsic (u : ℝ → Velocity → ℝ) (T κ ν : ℝ) :=
  ∃ s ∈ Ico (0:ℝ) T, ∃ a ∈ Ioc (0:ℝ) 1, ∀ ε > (0:ℝ), ∃ᶠ K in atTop,
    ∀ r ∈ Ioc (0:ℝ) a, ∀ y, ∀ s₀ t : ℝ, s ≤ s₀ → s₀ < t → t ≤ T →
      Over u κ K r y s₀ t → (∫ z in Ioc s₀ t, K+pressure (u z) r κ y) ≤ ε*r^ν

def Stationary (u : ℝ → Velocity → ℝ) (T κ ν : ℝ) :=
  ∃ s ∈ Ico (0:ℝ) T, ∃ a ∈ Ioc (0:ℝ) 1, ∀ ε > (0:ℝ), ∃ᶠ K in atTop,
    ∀ r ∈ Ioc (0:ℝ) a, ∀ y, ∀ s₀ t : ℝ, s ≤ s₀ → s₀ < t → t ≤ T →
      Over u κ K r y s₀ t → K*width r*(t-s₀) ≤ ε*r^ν

theorem impossible (h : MassTest u T κ) :
    ∃ s ∈ Ico (0:ℝ) T, ∀ᶠ K in atTop, ∀ r > (0:ℝ), ∀ y, ∀ s₀ t : ℝ,
      s ≤ s₀ → s₀ < t → t ≤ T → ¬ Over u κ K r y s₀ t := by
  obtain ⟨s,hs,B,_,hm⟩ := h
  refine ⟨s,hs,?_⟩
  filter_upwards [eventually_ge_atTop (4*B*reach^κ)] with K hK
  intro r hr y s₀ t ha hst ht hv
  have h₁ := one_pos.trans_le reach_big
  apply (hv t (right_mem_Icc.mpr hst.le)).not_ge
  refine ((hm t ⟨ha.trans hst.le,ht⟩).ball _ (mul_pos h₁ hr) y).trans ?_
  rw [Real.mul_rpow h₁.le hr.le]
  linarith only [mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg hr.le κ)]

theorem intrinsic_iff (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (ht : 0 < T) :
    Intrinsic u T (-γ-ν₀) ν₀ ↔ Partial.LocallyBounded u T := by
  constructor
  · rintro ⟨s,hs,a,ha,h⟩
    by_contra hn
    obtain ⟨δ,hδ,hw⟩ := FixedBall.singular hl hb hc
    obtain ⟨K,hK,r,hr,y,s₀,t,h₀,h₁,h₂,he,_,h₃⟩ := ((h _ (half_pos hδ)).and_eventually
      (hw T ht hn s hs a ha)).exists
    have hi := hK r hr y s₀ t h₀ h₁ h₂ h₃
    rw [he] at hi
    linarith only [hi,mul_pos hδ (Real.rpow_pos_of_pos hr.1 ν₀)]
  intro h
  obtain ⟨s,hs,hh⟩ := impossible ((Landing.criterion hl hb hc ht).mpr h)
  refine ⟨s,hs,1,⟨one_pos,le_rfl⟩,fun ε _ => Eventually.frequently ?_⟩
  filter_upwards [hh] with K hK
  exact fun r hr y s₀ t ha hst ht hv => (hK r hr.1 y s₀ t ha hst ht hv).elim

theorem stationary_iff (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (ht : 0 < T) :
    Stationary u T (-γ-ν₀) ν₀ ↔ Partial.LocallyBounded u T := by
  constructor
  · rintro ⟨s,hs,a,ha,h⟩
    by_contra hn
    obtain ⟨δ,hδ,hw⟩ := FixedBall.singular hl hb hc
    obtain ⟨K,hK,hb',r,hr,y,s₀,t,h₀,h₁,h₂,he,hm,h₃⟩ :=
      ((h (δ/262146) (by positivity)).and_eventually
        ((eventually_ge_atTop (1:ℝ)).and (hw T ht hn s hs a ha))).exists
    have hi := hK r hr y s₀ t h₀ h₁ h₂ h₃
    have hh := elapsed h₁.le ⟨hr.1,hr.2.trans ha.2⟩ (by linarith)
      (by linarith [S.soft.1,hb.exponent.1]) hb' hm hl (hs.1.trans h₀) y
    linarith only [hh,hi,he,mul_pos hδ (Real.rpow_pos_of_pos hr.1 ν₀)]
  intro h
  obtain ⟨s,hs,hh⟩ := impossible ((Landing.criterion hl hb hc ht).mpr h)
  refine ⟨s,hs,1,⟨one_pos,le_rfl⟩,fun ε _ => Eventually.frequently ?_⟩
  filter_upwards [hh] with K hK
  exact fun r hr y s₀ t ha hst ht hv => (hK r hr.1 y s₀ t ha hst ht hv).elim

end FixedBall
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
