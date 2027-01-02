import FengWangKac.BoltzmannLandingDeficit

/-! # Local and exterior loss estimates after removal of a positive angular gain -/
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
namespace Landing
open Fisher.LocalCap
open LocalMass.Interior CriticalBand CapMass
open RibbonPatch (Wide wide_scales plate)
open Partial Relaxation
variable {Y₁ η₁ D₁ D₂ N₁ N₂ P₂ X₂ W₂ U₂ μ₂ q₁ q₂ s₁ s₂ r₂ r₃ a₂ a₃ b₁' c₁ c₂ e₂ e₄ : ℝ}
variable {Ω : Set Velocity} {e₁' e₂' : Direction} {I₁ I₂ : Set ℝ} {S₁ : Set Direction}
variable {B₁ M₁ M₀ a₁ C₁ Z₁ W₀ W₁ b₂ k₂ K₁ H₅ τ₁ : ℝ} {n₂ n₃ k' : ℕ}
variable {O : Orthogonal} {ζ σ' σ₁' σ₂' : Direction} {o z' : Velocity}
local notation "spd" => Boltzmann.speed

theorem local_loss (hg : Charges b ν₀ G) (hγ : VerySoft γ) (hR : 0 < R)
    (hq : 0 < q) (hq' : q ≤ R) (x : Velocity) (p : Pair) :
    arrival b γ x R q p - effect b γ (CapMass.cap R) x p ≤
      G/q * spd p ^ (γ+1) := by
  have hG := zero_le_one.trans hg.size
  rcases (speed_nonneg p).eq_or_lt with h|h
  · have hn : γ ≠ 0 := by linarith [hγ.2]
    have hn' : γ+1 ≠ 0 := by linarith [hγ.2]
    simp [arrival,effect,LocalMass.action,LocalMass.swing,← h,Real.zero_rpow hn,
      Real.zero_rpow hn']
  obtain ⟨hi,he⟩ := difference (γ := γ) (x := x) hg hR hq h
  have hh := (hg.linear (incoming p)).scale (by positivity : 0 ≤ spd p^(γ+1)/q)
  refine he ▸ (le_trans (integral_mono hi hh.integrable ?_) (hh.le.trans_eq ?_))
  · intro σ
    exact (diff_le hR hq hq' h b x γ σ).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (min_le_left _ _) (b.nonneg _)) (by positivity))
  ring

theorem far_loss (hg : Charges b ν₀ G) (hR : 0 < R)
    (hq : 0 < q) (hq' : q ≤ R) (hd : 0 < spd p) (x : Velocity) (γ : ℝ) :
    arrival b γ x R q p - effect b γ (CapMass.cap R) x p ≤
      G*q^(-ν₀) * spd p ^ (γ+ν₀) := by
  obtain ⟨hi,he⟩ := difference (γ := γ) (x := x) hg hR hq hd
  have hh := (hg.minimum (incoming p) (q/spd p) (div_pos hq hd)).scale
    (by positivity : 0 ≤ spd p^(γ+1)/q)
  rw [← he]
  refine (integral_mono hi hh.integrable (diff_le hR hq hq' hd b x γ)).trans
    (hh.le.trans_eq ?_)
  rw [Real.rpow_neg hq.le]
  have h := CapMass.loss_scale hd hq γ ν₀ G
  rw [mul_right_comm,← h]
  field_simp

theorem outside (hg : Charges b ν₀ G) (hγ : VerySoft γ) (hR : 0 < R)
    (hq : 0 < q) (hv : R ≤ ‖p.1-x‖) :
    arrival b γ x R q p ≤ effect b γ (CapMass.cap R) x p := by
  rcases (speed_nonneg p).eq_or_lt with h|h
  · have hn : γ ≠ 0 := by linarith [hγ.2]
    rw [arrival,← h,Real.zero_rpow hn,zero_mul]
    exact CapMass.outside_loss b hR hv γ
  obtain ⟨hi,he⟩ := difference (γ := γ) (x := x) hg hR hq h
  rw [← sub_nonpos,← he]
  apply integral_nonpos
  intro σ
  exact (full_loss b γ x R q p σ).trans_eq (by rw [cap_zero hR hv,mul_zero,mul_zero]; rfl)

end Landing
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
