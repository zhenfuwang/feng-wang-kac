import FengWangKac.BoltzmannCriticalBandWeighted

/-! # The critical mass test from a finite unweighted endpoint bound -/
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

theorem all_balls (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hk : 2 ≤ κ) (he : κ = -(γ+ν₀)) (hp : (κ-3)*(1-P) = κ)
    (hs : 0 ≤ s) (hτ : s < τ) (hw : ∀ t ∈ Icc s T, BalanceTail.Decay (u t) P X)
    (hj : 0 < j) (hε : 0 < ε) :
    ∃ a > (0:ℝ), ∀ t ∈ Icc τ T, ∀ r ∈ Ioc (0:ℝ) a, WindowMass.Small (u t) κ j ε r := by
  obtain ⟨a,ha,h⟩ := weighted_cap hl hb hk he hp hs hτ hw hj
    (show 0 < ε/(2*2^κ) by positivity)
  refine ⟨a/2,by positivity,?_⟩
  intro t ht r hr y
  have hf := hl.density t (hs.trans (hτ.le.trans ht.1))
  have hr' := hr.1
  have h₂ : 0 < 2*r := by positivity
  have hy := bracket_pos y
  refine (mul_le_mul_of_nonneg_left (returned hf h₂ le_rfl y) (by positivity)).trans ?_
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left (h _ ht _ ⟨h₂,by linarith [hr.2]⟩ y)
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hr'.le]
  field_simp

theorem test (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hk : 2 ≤ κ) (he : κ = -(γ+ν₀)) (hp : (κ-3)*(1-P) = κ)
    (hs : 0 ≤ s) (ht : s < T) (hw : ∀ t ∈ Icc s T, BalanceTail.Decay (u t) P X)
    (hj : 0 < j) (hε : 0 < ε) (H : ℝ) :
    WindowMass.InteriorTest u T κ ν₀ j ε H := by
  obtain ⟨τ,hτ,hT⟩ := exists_between ht
  obtain ⟨a,ha,h⟩ := all_balls hl hb hk he hp hs hτ hw hj hε
  refine ⟨1,one_pos,?_⟩
  filter_upwards [Ioc_mem_nhdsGT ha,small_cost hb.exponent.1 (sub_pos.mpr hT) H] with r hr hh
  intro t ht' x _
  exact h t ⟨by linarith [ht'.1],ht'.2.le⟩ r hr x

end CriticalBand
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
