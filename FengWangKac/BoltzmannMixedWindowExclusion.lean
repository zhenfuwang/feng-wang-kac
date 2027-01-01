import FengWangKac.BoltzmannLossWindowGlobal

/-! # Contact at the time scale set by the capped loss -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace MixedWindow
open RightPeak Partial.Smoothing
open Superlevel
open Appendix.Regularized Fisher.LocalCap
open Comparison hiding remainder
open Superlevel (gate)
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {H Z : ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}
variable {B₂ B₃ Bₙ H₀ C₀ L₀ D₀ U₀ K₀ K₁ K₂ m₀ ℓ a₀ a₁ a₂ δ₀ ρ₀ τ₁ μ₀ Λ₀ : ℝ}
variable {k p q : ℕ}
variable {R₀ R₁ C₁ d₀ d₁ z₀ z₁ Y₀ Y₁ P₀ P₁ N₀ N₁ b₀ b₁ t₁ : ℝ}
variable {T₀ T₁ t₂ ρ₁ C₂ κ : ℝ} {H₁ H₂ : ℝ → ℝ}
variable {r₀ R₂ : ℝ} {P₂ : Powers γ ν₀ A}
open Partial
variable {θ p₀ c₀ d₂ L₁ : ℝ} {Z₀ : ℝ → ℝ}
variable {P Q W₀ G₀ F₀ D₁ A₀ V₀ a₀' k₀ k₁ e₀ e₁ R₃ Q₀ m₁ μ τ₂ ζ : ℝ}
open BalanceTail
variable {z₃ E₀ W₁ N₀ G₁ P₃ P₄ : ℝ}
open CriticalTail
open HighTail (index index_mem)
variable {F₁ : ℝ → ℝ} {e W₂ D₂ a₃ X₁ H₃ ζ₀ : ℝ}
variable {J₀ J₁ H₄ H₅ M₀ ε₀ : ℝ}
open LossWindow CriticalWindow
variable {p₁ q₁ w₀ ε₁ ε₂ κ₀ η₀ η₁ : ℝ}

theorem no_contact (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (ht : 0 ≤ t) (hR : Ready (u t) γ R)
    (h : Choice b ν₀ l R (8*K) P Q L δ)
    (hP : 0 < P) (hcrit : P*(3+γ+ν₀) = 3)
    (hk : 0 < K) (hM : 1 ≤ M) (hX : 0 < X)
    (hz : z = X*M^(P-Q)) (hB : B = BalanceTail.rate γ Q K X M)
    (hc : CappedLoss.Bound (u t) γ M B)
    (hh : tail (M/2) (u t) ≤ X*(M/2)^(1-Q))
    (he : X*M^(1-Q)/2 ≤ tail M (u t))
    (hv : -(b.betaTwo*B*(X*M^(1-Q))) + CriticalWindow.price b B Q * CriticalWindow.exterior u M (CriticalWindow.speed δ z P) t ≤
      applyGate M (u t) (flux b γ (u t))) : False := by
  have h₀ := one_pos.trans_le hM
  have hB' : 0 < B := hB.symm ▸ BalanceTail.rate_pos γ Q hk hX h₀
  have hf := CriticalWindow.contact hl ht h₀ hX hB' hc hh hv
  have hp := CriticalWindow.paid hl ht h₀ hX hB' hc hh hv
  have hz' : 0 < z := hz.symm ▸ (by positivity : 0 < X*M^(P-Q))
  rw [CriticalWindow.exterior,max_eq_right ht] at hf
  have hU := CriticalWindow.speed_one h.positive hz' hP
  have hu : z ≤ δ := by
    by_contra! h'
    rw [CriticalWindow.speed_eq h.positive h'.le,remainder] at hf
    have h₁ : outer M (u t) 1 = Superlevel.excess M (u t) := by
      ext v
      exact indicator_of_mem (show v ∈ {v | 1 ≤ bracket v} from bracket_ge_one v) _
    rw [h₁] at hf
    unfold Superlevel.tail at he
    linarith only [he,hf,show 0 < X*M^(1-Q) by positivity]
  have hr := radius_pos (one_pos.trans_le h.large) hz' h₀ P
  have hs := (mul_le_mul_of_nonneg_left (size_estimate hR.density h₀ hh)
    (by have := hR.radius; positivity : 0 ≤ 256*R)).trans (CriticalWindow.estimate h h₀ hz' hz)
  have hj := hR.band_lower hb h₀ hr (CriticalWindow.fits h hP hz' hu hM) hs hU
    (show Expected volume (outer M (u t) (CriticalWindow.speed δ z P)) (X*M^(1-Q)/4) from
      ⟨outer_int hR.density h₀ _,hf.le⟩) hp (by positivity : 0 < X*M^(1-Q)/4)
    (by linarith only [he])
  rw [hB] at hj
  have ha := h.wins hP hcrit hX h₀ hz
  rw [CriticalWindow.speed,min_eq_right hu] at hj
  have hy : BalanceTail.rate γ Q (8*K) X M = 8*BalanceTail.rate γ Q K X M := by
    unfold BalanceTail.rate
    ring
  rw [hy] at ha
  exact (mul_lt_mul_of_pos_right ha (by positivity : 0 < X*M^(1-Q))).not_ge
    (by linarith only [hj])

end MixedWindow
end FengWangKac.Boltzmann.Continuation.Viscosity
