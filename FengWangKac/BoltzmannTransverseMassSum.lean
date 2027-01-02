import FengWangKac.BoltzmannTransverseMassPotential
import FengWangKac.BoltzmannLogMorreyWeights

/-! # Truncated inverse distance to any line for growth above order two -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace LocalMass.Transverse
open Fisher.LocalCap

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
variable {Ω Ω' : Set Velocity} {u₁ u₂ e₁' e₂' : Velocity} {a₂ b₂ c₂ h₃ : ℝ}
variable {G₁ G₂ G₃ : ℝ} {μ : Measure Velocity}

def charge (D B j : ℝ) := stepCost D B j / (2^(j-2)-1)

def price (D B j : ℝ) := 2 + charge D B j

theorem Distribution.summable (h : Distribution g x D B j ρ) :
    0 < charge D B j ∧ stepCost D B j = charge D B j * (2^(j-2)-1) := by
  have hh := sub_pos.mpr (Real.one_lt_rpow (by norm_num : (1:ℝ) < 2)
    (sub_pos.mpr h.power))
  have ht := h.tube_pos
  exact ⟨div_pos (show 0 < stepCost D B j by unfold stepCost; positivity) hh,
    (div_mul_cancel₀ _ hh.ne').symm⟩

theorem Distribution.line (h : Distribution g x D B j ρ) (hr : 0 < r) (hρ : ρ ≤ r)
    (e : Direction) : Expected volume (truncated g x e r) (price D B j) := by
  obtain ⟨hc,he⟩ := h.summable
  have hj := sub_pos.mpr h.power
  have h₀ (t : ℝ) (ht : 0 < t) (hu : 1 ≤ 2*t) :
      (∫ w, truncated g x e t w) ≤ 2 := by
    exact (h.coarse ht e).le.trans ((inv_le_iff_one_le_mul₀ ht).mpr (by linarith))
  refine ⟨(h.coarse hr e).integrable,?_⟩
  have h₁ := Kato.InteriorTrace.LogMorrey.descend (E := fun s =>
    ρ ≤ s → (∫ w, truncated g x e s w) ≤ 2 + charge D B j*(1-s^(j-2))) 1
  have hh : ∀ s ∈ Ioc (0:ℝ) 1, ρ ≤ s →
      (∫ w, truncated g x e s w) ≤ 2 + charge D B j*(1-s^(j-2)) := by
    refine h₁ ?_
    intro s hs ih hs'
    rcases le_total 1 (2*s) with h₂|h₂
    · exact (h₀ _ hs.1 h₂).trans (le_add_of_nonneg_right
        (mul_nonneg hc.le (sub_nonneg.mpr (Real.rpow_le_one hs.1.le hs.2 hj.le))))
    have h₃ := ih _ (left_mem_Icc.mpr h₂) (by linarith only [hs',hs.1])
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hs.1.le] at h₃
    have h₄ := h.step hs.1 h₂ hs' e
    rw [he] at h₄
    linarith only [h₃,h₄]
  unfold price
  rcases le_total r 1 with hu|hu
  · exact (hh _ ⟨hr,hu⟩ hρ).trans (add_le_add le_rfl
      (mul_le_of_le_one_right hc.le (sub_le_self _ (by positivity))))
  exact (h₀ _ hr (by linarith)).trans (le_add_of_nonneg_right hc.le)

end LocalMass.Transverse
end FengWangKac.Boltzmann.Continuation.Viscosity
