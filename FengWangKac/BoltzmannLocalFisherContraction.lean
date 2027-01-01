import FengWangKac.BoltzmannLocalFisherWindows

/-! # Absorb the coarse time distribution with a strictly higher power -/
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
namespace LocalFisher
open LocalMass.Interior CriticalBand Sharp.Rosenthal Appendix.Regularized
open RibbonPatch LossWindow Superlevel
variable {e₁' e₂' : Direction} {I₁ I₂ : Set ℝ} {S₁ : Set Direction}
variable {η₁ η₂ D₁ D₂ N₁ N₂ P₂ X₂ W₂ U₂ μ₂ q₁ q₂ s₁ s₂ r₂ r₃ a₂ a₃ b₁' c₁ c₂ e₂ e₄ : ℝ}

theorem ratio (hp : P < j) (hj : j < 3) :
    ∃ J ≥ (2:ℝ), 4/J^3*J^P ≤ 1/2 ∧ 4/J^3*J^j ≤ 1 := by
  obtain ⟨J,hJ,hh⟩ := ((eventually_ge_atTop (2:ℝ)).and
    (large_cost (sub_pos.mpr hj) (by norm_num : (0:ℝ) < 1/2) 4)).exists
  have hp' : 0 < J := by linarith
  rw [neg_sub,Real.rpow_sub hp',Real.rpow_ofNat,← mul_div_assoc,
    mul_comm (4:ℝ),mul_div_assoc,← mul_comm (4/J^3)] at hh
  exact ⟨J,hJ,(mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ J) hp.le)
    (by positivity : 0 ≤ 4/J^3)).trans hh,by linarith only [hh]⟩

theorem contract (hr : 0 < r) (hJ : 0 < J) (hd : 0 < δ) (hB : 0 ≤ B)
    (h₁ : 4/J^3*J^P ≤ 1/2) (h₂ : 4/J^3*J^j ≤ 1) :
    4*(δ/(8*J^P)*(J*r)^P)+4/J^3*(δ*(J*r)^P+B*(J*r)^j) ≤ δ*r^P+B*r^j := by
  rw [Real.mul_rpow hJ.le hr.le,Real.mul_rpow hJ.le hr.le,
    show 4*(δ/(8*J^P)*(J^P*r^P)) = δ*r^P/2 by field_simp; norm_num]
  linarith only [mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ δ*r^P),
    mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ B*r^j)]

theorem coarse (hl : S.Limit φ u) (hH : 0 < H) (hr : 0 < r) (ht : H*r^ν ≤ T) :
    controlled u T H ν r (H*r^ν) := by
  intro A hA
  rcases (FreeCone.levels u T H ν r A).eq_empty_or_nonempty with he|⟨t,ht',x,hx⟩
  · rw [he,measureReal_empty,mul_zero]
    positivity
  have hf := hl.density t ((sub_nonneg.mpr ht).trans ht'.1.le)
  have ha := hx.le.trans ((setIntegral_le_integral hf.integrable
    (ae_of_all _ hf.nonneg)).trans_eq hf.mass)
  have hm := measureReal_mono (μ := volume)
    (show FreeCone.levels u T H ν r A ⊆ Ioo (T-H*r^ν) T from fun _ h => h.1)
    measure_Ioo_lt_top.ne
  rw [Real.volume_real_Ioo_of_le (sub_le_self _ (by positivity)),sub_sub_cancel] at hm
  exact (mul_le_of_le_one_left measureReal_nonneg ha).trans hm

end LocalFisher
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
