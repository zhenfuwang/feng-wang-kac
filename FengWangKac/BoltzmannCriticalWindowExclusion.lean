import FengWangKac.BoltzmannCriticalWindowBalance

/-! # Excluding first contact by angular dispersion in the critical time window -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace CriticalWindow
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

theorem no_contact (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (ht : 0 ≤ t) (hR : Ready (u t) γ R)
    (h : Choice b ν₀ l R (8*K) W₀ Q L δ)
    (hW : 0 < W₀) (hw : 1/W₀ = ν₀/3) (hP : 0 < P)
    (hk : 0 < K) (hM : 1 ≤ M) (hX : 0 < X)
    (hz : z = X*M^(P-Q)) (hB : B = budget K γ z (P*ν₀/3) M)
    (hc : CappedLoss.Bound (u t) γ M B)
    (hh : tail (M/2) (u t) ≤ X*(M/2)^(1-Q))
    (he : X*M^(1-Q)/2 ≤ tail M (u t))
    (hv : -(b.betaTwo*B*(X*M^(1-Q))) + price b B Q * exterior u M (speed δ z W₀) t ≤
      applyGate M (u t) (flux b γ (u t))) : False := by
  have h₀ := one_pos.trans_le hM
  have hB' : 0 < B := hB.symm ▸ budget_pos hk h₀ _ _ _
  have hf := contact hl ht h₀ hX hB' hc hh hv
  have hp := paid hl ht h₀ hX hB' hc hh hv
  have hz' : 0 < z := hz.symm ▸ (by positivity : 0 < X*M^(P-Q))
  rw [exterior,max_eq_right ht] at hf
  have hU := speed_one h.positive hz' hW
  have hu : z ≤ δ := by
    by_contra! h'
    rw [speed_eq h.positive h'.le,remainder] at hf
    have h₁ : outer M (u t) 1 = Superlevel.excess M (u t) := by
      ext v
      exact indicator_of_mem (show v ∈ {v | 1 ≤ bracket v} from bracket_ge_one v) _
    rw [h₁] at hf
    unfold Superlevel.tail at he
    linarith only [he,hf,show 0 < X*M^(1-Q) by positivity]
  have hr := radius_pos (one_pos.trans_le h.large) hz' h₀ P
  have hs := (mul_le_mul_of_nonneg_left (size_estimate hR.density h₀ hh)
    (by have := hR.radius; positivity : 0 ≤ 256*R)).trans (estimate h h₀ hz' hz)
  have hj := hR.band_lower hb h₀ hr (fits h hP hz' hu hM) hs hU
    (show Expected volume (outer M (u t) (speed δ z W₀)) (X*M^(1-Q)/4) from
      ⟨outer_int hR.density h₀ _,hf.le⟩) hp (by positivity : 0 < X*M^(1-Q)/4)
    (by linarith only [he])
  rw [hB] at hj
  have ha := wins h S.soft hW hw h₀ hz' hu P
  exact (mul_lt_mul_of_pos_right ha (by positivity : 0 < X*M^(1-Q))).not_ge
    (by linarith only [hj])

end CriticalWindow
end FengWangKac.Boltzmann.Continuation.Viscosity
