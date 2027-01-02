import FengWangKac.BoltzmannTransverseDecayPartner

/-! # Restriction to distant partners and compatibility of the angular resolution -/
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
namespace TransverseDecay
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
variable {Ω : Set Velocity} {M₃ c₃ G₃ l₃ A₃ : ℝ}
open RibbonPatch (plate packet_bound)
open CriticalBand (packet sample_packet)

theorem outside (hw : Transverse.Partners f g x X M B j ρ)
    (h : d ≤ 1/(2*M)) (hi : Integrable (fun w => g w * ψ w)) :
    (∫ w in (closedBall x d)ᶜ, g w * ψ w) = ∫ w, g w * ψ w := by
  have hM := hw.radius
  have he : (∫ w in closedBall x d, g w * ψ w) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with w ha
    rw [mem_closedBall,dist_comm,dist_eq_norm] at ha
    have hh : d < X/M := by
      refine h.trans_lt ?_
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [hw.size]
    have hz := (hw.nonneg w).eq_or_lt.resolve_right
      fun hp => not_lt_of_ge ha (hh.trans_le (hw.away w hp))
    rw [← hz,zero_mul]; rfl
  have ht := integral_add_compl (s := closedBall x d) measurableSet_closedBall hi
  rw [he,zero_add] at ht
  exact ht

theorem enough (hX : 1 ≤ X) (hK : 1 ≤ K) (hJ : 16*X*K ≤ J)
    (hJL : L = J^6) (hl : 16*L ≤ Z₁^3) (hz : Z₁^6*r = 1) (hr : 0 < r) :
    L*r ≤ (3*r)/(4*(X*K)*r) := by
  have hj : 16 ≤ J := by linarith only [hJ,one_le_mul_of_one_le_of_one_le hX hK]
  have hL : 16*J ≤ L := (long hj).trans_eq hJL.symm
  have hL' : 0 < L := by linarith
  have hd : (16*L)^2*r ≤ 1 := by
    rw [← hz,show Z₁^6 = (Z₁^3)^2 by ring]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hl 2) hr.le
  rw [le_div_iff₀ (by positivity)]
  have hu := mul_le_mul_of_nonneg_right (show 4*(X*K) ≤ 16*L by linarith)
    (by positivity : 0 ≤ L*r*r)
  linarith only [hu,mul_le_mul_of_nonneg_right hd hr.le,hr]

end TransverseDecay
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
