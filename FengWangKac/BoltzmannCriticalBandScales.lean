import FengWangKac.BoltzmannCriticalBandPartner

/-! # Absorbing the errors from all other angles into the band loss -/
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
namespace CriticalBand
variable {η₁ η₂ D₁ D₂ N₁ N₂ P₂ X₂ W₂ U₂ μ₂ q₁ q₂ s₁ s₂ r₂ r₃ a₂ a₃ b₁' c₁ c₂ e₂ e₄ : ℝ}
open LocalMass.Interior

structure Scales (G H K ν₀ J ξ A L Q c : ℝ) : Prop where
  large : 2 ≤ A
  cover : 2*J ≤ A
  far : 16*A ≤ L
  focus : 16*L ≤ Q
  discount : 0 < c
  absorb : fee G A L Q H K K ν₀ - J^(-ν₀)*ξ ≤ -c

theorem scales (hν : 0 < ν₀) (hJ : 0 < J) (hξ : 0 < ξ) (G H K : ℝ) :
    ∃ A L Q c, Scales G H K ν₀ J ξ A L Q c := by
  let c := J^(-ν₀)*ξ/2
  let V := 10000000*128*G*K
  have hc : 0 < c := by unfold c; positivity
  have h₁ : Tendsto (fun a : ℝ => V*a^(-ν₀)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hν).const_mul V
  obtain ⟨A,ha,ha',hA⟩ := ((eventually_ge_atTop (2:ℝ)).and
    ((eventually_ge_atTop (2*J)).and (h₁.eventually (gt_mem_nhds
      (show 0 < c/3 by positivity))))).exists
  have h₂ : Tendsto (fun z : ℝ => V*(A^5/z)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := A^5) |>.div_atTop tendsto_id |>.const_mul V)
  obtain ⟨L,hl,hL⟩ := ((eventually_ge_atTop (16*A)).and (h₂.eventually (gt_mem_nhds
    (show 0 < c/3 by positivity)))).exists
  have h₃ : Tendsto (fun z : ℝ => 128*(128*16^3*K)*G*z^(-ν₀)+H*G*(A/z)) atTop
      (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hν).const_mul (128*(128*16^3*K)*G)).add
      ((tendsto_const_nhds (x := A)).div_atTop tendsto_id |>.const_mul (H*G))
  obtain ⟨Q,hq,hQ⟩ := ((eventually_ge_atTop (16*L)).and (h₃.eventually (gt_mem_nhds
    (show 0 < c/3 by positivity)))).exists
  refine ⟨A,L,Q,c,ha,ha',hl,hq,hc,?_⟩
  dsimp only [c,V,fee,variationCost] at *
  linarith only [hA,hL,hQ]

end CriticalBand
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
