import FengWangKac.BoltzmannCriticalBandShell

/-! # Summing oscillations with a geometric time error independent of the number of scales -/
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

def cost (κ ν₀ : ℝ) := (2*(4:ℝ)^κ/(4:ℝ)^ν₀) / (1-((2:ℝ)^ν₀)⁻¹)

theorem ratio (hν : 0 < ν₀) : 0 < 1-((2:ℝ)^ν₀)⁻¹ :=
  sub_pos.mpr (inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) hν))

theorem cost_pos (hν : 0 < ν₀) (κ : ℝ) : 0 < cost κ ν₀ :=
  div_pos (by positivity) (ratio hν)

theorem telescope (hν : 0 < ν₀) (hr : 0 < r) (κ D : ℝ) :
    cost κ ν₀*D/(2*r)^ν₀ + 2*r^(-κ)*(D*(4*r)^κ/(4*r)^ν₀) = cost κ ν₀*D/r^ν₀ := by
  have h : 2*(4:ℝ)^κ/(4:ℝ)^ν₀ = cost κ ν₀ * (1-((2:ℝ)^ν₀)⁻¹) :=
    (div_mul_cancel₀ _ (ratio hν).ne').symm
  rw [scaled_error hr,h,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hr.le]
  field_simp
  ring

theorem sum (hf : Density f) (hg : Density g) (hk : 2 ≤ κ) (hu : κ ≤ 3)
    (ha : 0 < a) (hQ : 1 ≤ Q) (hn : 3 ≤ n) (hν : 0 < ν₀)
    (hD : 0 ≤ D) (ht : Oscillation f g n κ ν₀ Q D a y) :
    pressure f a κ y ≤ 1 + 2*price n Q*pressure g a κ y + cost κ ν₀*D/a^ν₀ := by
  have hk' : 0 < κ := by linarith
  have hp : 0 ≤ price n Q := by unfold price; positivity
  have hc := cost_pos hν κ
  have h : ∀ m : ℕ, ∀ r ≥ a, 1 ≤ 2^m*r →
      pressure f r κ y ≤ 1 + 2*price n Q*softened g r κ y + cost κ ν₀*D/r^ν₀ := by
    intro m
    induction m with
    | zero =>
      intro r hr h₁
      rw [pow_zero,one_mul] at h₁
      have hr' := ha.trans_le hr
      have hh : 0 ≤ softened g r κ y := integral_nonneg (soft_nn hg hr' κ y)
      exact (pressure_large hf h₁ hk' y).trans (le_add_of_le_of_nonneg
        (le_add_of_nonneg_right (by positivity)) (by positivity))
    | succ m ih =>
      intro r hr h₁
      rw [pow_succ,mul_assoc] at h₁
      have h₂ := ih (2*r) (by linarith) h₁
      have h₃ := shell hf hg hk hu (ha.trans_le hr) hQ hn
        (show Oscillation f g n κ ν₀ Q D r y from fun _ h' => ht _ (hr.trans h'))
      linarith only [h₂,h₃,telescope hν (ha.trans_le hr) κ D]
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (1/a) (by norm_num : (1:ℝ) < 2)
  refine (h m a le_rfl ((div_le_iff₀ ha).mp hm.le)).trans (add_le_add (add_le_add le_rfl ?_) le_rfl)
  exact mul_le_mul_of_nonneg_left
    (integral_mono (soft_int hg ha hk' y) (cut_int hg hk' ha y) (soft_le hg ha hk' y))
    (by positivity)

end CriticalBand
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
