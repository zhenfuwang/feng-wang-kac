import FengWangKac.BoltzmannAngularWindowWeighted

/-! # Local critical decay and bounded global mass ratios imply regularity -/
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
namespace AngularWindow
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


variable {u₁ : ℝ → Velocity → ℝ} {V₂ J₂ P₂ ρ₃ k₀ j₀ b₃ ε₄ : ℝ}
variable {w₀ : Tuning κ ν₀} {D₁ η₁ ℓ₁ σ₃ ρ₄ ρ₅ : ℝ}

open Partial

theorem regular (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (hT : 0 < T) (hD : 0 < D₁)
    (h : FreeCone.Caps u T D₁ ν₀ (-γ-ν₀) M) (h₀ : Local u T D₁ ν₀ (-γ-ν₀)) :
    LocallyBounded u T := by
  have hk : 2 ≤ -γ-ν₀ := by linarith
  have hn := hb.exponent.1
  obtain ⟨a,B,hh⟩ := make hl hT hD hn (by linarith) h
  obtain ⟨δ,hδ,hs⟩ := WindowMass.shortened hl hb hc hD
  exact hs _ hT (test hl hb hk (by ring) hh h₀ (by positivity) hδ)

theorem of_caps (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (hT : 0 < T) (hD : 0 < D₁)
    (h : ∀ ε > (0:ℝ), FreeCone.Caps u T D₁ ν₀ (-γ-ν₀) ε) :
    LocallyBounded u T := by
  refine regular hl hb hc hT hD (h 1 one_pos) ?_
  intro Y _ ε hε
  filter_upwards [h ε hε,small_cost hb.exponent.1 hT D₁,self_mem_nhdsWithin] with r hr h₁ h₂
  intro t ht y _
  exact (CapMass.sample_peak (hl.density _ ((sub_nonneg.mpr h₁).trans ht.1))
    (mem_Ioi.mp h₂) y).trans (hr t ht)

theorem from_regular (hl : S.Limit φ u) (hn : 0 < ν₀) (hk : κ < 3)
    (hT : 0 < T) (h : LocallyBounded u T) (D₁ : ℝ) :
    ∀ ε > (0:ℝ), FreeCone.Caps u T D₁ ν₀ κ ε := by
  obtain ⟨d,hd,M,hM,hm⟩ := h
  intro ε hε
  filter_upwards [self_mem_nhdsWithin,small_cost hn hT D₁,small_cost hn (half_pos hd) D₁,
    small_cost (sub_pos.mpr hk) hε (π*4/3*M)] with r hr ht hh hq
  intro t htt
  have hr' := mem_Ioi.mp hr
  have h₁ := hl.density t ((sub_nonneg.mpr ht).trans htt.1)
  have h₂ : t ∈ Metric.ball T d := by
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith only [hh,htt.1,htt.2,hd]
  apply CapMass.peak_le
  intro x
  refine (CapMass.sample_ball h₁ hr' x).trans ((WindowMass.height h₁ (hm t h₂) hr' x).trans ?_)
  have h₃ := mul_le_mul_of_nonneg_right hq (by positivity : 0 ≤ r^κ)
  rw [mul_assoc,← Real.rpow_add hr',sub_add_cancel,Real.rpow_ofNat] at h₃
  exact h₃

end AngularWindow
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
