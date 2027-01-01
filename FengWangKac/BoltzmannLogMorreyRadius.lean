import FengWangKac.BoltzmannLogMorreyPressure
import FengWangKac.BoltzmannMorreyDataOuter

/-! # Matching the initial pressure window to the terminal smoothing radius -/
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
namespace LogMorrey
open Frozen.Portion
open LocalMass.Interior
variable {B₁ M₁ M₀ a₁ c₁ C₁ Z₁ W₀ W₁ b₂ k₂ N₁ K₁ H₅ τ₁ D₂ : ℝ} {q₀ : ℝ → Velocity → ℝ} {n₂ n₃ k' : ℕ}

open CriticalBand

def allowance (κ τ I : ℝ) :=
  max (CapMass.budget (CapMass.MorreyData.baseCost τ) 3 κ) (amplification*(1+I))

theorem allowance_ge (κ τ : ℝ) (hi : 1 ≤ I) : I ≤ allowance κ τ I :=
  (le_trans (le_add_of_nonneg_left zero_le_one)
    (le_mul_of_one_le_left (by linarith : 0 ≤ 1+I) amplification_one)).trans (le_max_right _ _)

theorem match_time (ht : 0 < T) (hδ : 0 < δ) (ha : 0 < a) (hν : 0 < ν₀) :
    ∃ r ∈ Ioc (0:ℝ) a, δ*r^ν₀ ≤ T ∧ (r = a ∨ T = δ*r^ν₀) := by
  rcases le_total (δ*a^ν₀) T with h|h
  · exact ⟨a,⟨ha,le_rfl⟩,h,Or.inl rfl⟩
  let r := (T/δ)^(ν₀⁻¹)
  have hr : 0 < r := by unfold r; positivity
  have he : δ*r^ν₀ = T := by
    unfold r
    rw [← Real.rpow_mul (by positivity : 0 ≤ T/δ),
      inv_mul_cancel₀ hν.ne',Real.rpow_one,mul_div_cancel₀ _ hδ.ne']
  refine ⟨r,⟨hr,?_⟩,he.le,Or.inr he.symm⟩
  exact le_of_not_gt fun hh => h.not_gt (he ▸ mul_lt_mul_of_pos_left
    (Real.rpow_lt_rpow ha.le hh hν) hδ)

theorem start_budget (hl : S.Limit φ u) (hk : 0 < κ) (hκ : κ < 3)
    (ha : a ∈ Ioc (0:ℝ) 1) (hτ : 0 < τ)
    (hi : AllCuts f κ I) (hw : Window u κ ν₀ δ amplification 0 T)
    (hv : ∀ t ∈ Icc (0:ℝ) T, velocityL1 (u t) (thermal τ w) ≤ a^(3:ℝ))
    (hr : 0 < r) (he : r = a ∨ T = δ*r^ν₀) (ht : t ∈ Icc (0:ℝ) T) :
    Budget (u t) r κ (allowance κ τ I) := by
  intro x
  rcases he with rfl|he
  · have hf := hl.density _ ht.1
    have hB := CapMass.MorreyData.base_one hτ
    have hg := CapMass.MorreyData.outer_growth hf hτ hr (hv t ht)
    exact ((hg.ball hf hB (by norm_num) x).full_cut hf (by linarith) hk hκ hr ha.2).le.trans
      (le_max_left _ _)
  have hh := hw 0 T le_rfl le_rfl r hr (by simpa using he.le) x t ht 0
    (left_mem_Icc.mpr (ht.1.trans ht.2))
  rw [hl.initial] at hh
  exact ((le_add_of_nonneg_left zero_le_one).trans hh).trans
    ((mul_le_mul_of_nonneg_left (add_le_add le_rfl (hi r hr x))
      (zero_le_one.trans amplification_one)).trans (le_max_right _ _))

end LogMorrey
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
