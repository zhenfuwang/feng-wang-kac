import FengWangKac.BoltzmannLocalFisherPhysicalUniform

/-! # The mixed critical scale of the physical Fisher measure -/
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
open Sharp.Sobolev Comparison.GradientChaos
variable {G₃ : Velocity → Velocity}

/-- Weak time control uniform in the radius. The time interval does not
    depend on the radius or on the height. -/
def Mixed (u : ℝ → Velocity → ℝ) (T q a : ℝ) :=
  ∀ ε > (0:ℝ), ∃ s ∈ Ico (0:ℝ) T, ∀ r > (0:ℝ), ∀ A > (0:ℝ),
    A^q * volume.real {t ∈ Ioo s T | ∃ x : Velocity,
      A * r^a < ∫ v in closedBall x (4*r), field (canonical (u t)) v} ≤ ε

theorem Mixed.to_physical (h : Mixed u T q a) (hn : 0 < ν) (hq : 1 ≤ q)
    (ha : (a-(κ-2))*q = ν) : Physical u T 1 ν κ := by
  intro δ hd
  obtain ⟨s,hs,hh⟩ := h (δ^q) (by positivity)
  filter_upwards [small_cost hn (sub_pos.mpr hs.2) 1,self_mem_nhdsWithin] with r he hr
  intro A hA
  have hp := mem_Ioi.mp hr
  rw [Real.rpow_add hp]
  rcases le_total A (δ*r^(κ-2)) with h₀|h₀
  · have hm := measureReal_mono (μ := volume) (show physical u T 1 ν r A ⊆ Ioo (T-1*r^ν) T
      from fun _ h' => h'.1) measure_Ioo_lt_top.ne
    rw [Real.volume_real_Ioo_of_le (sub_le_self _ (by positivity)),sub_sub_cancel,one_mul] at hm
    exact (mul_le_mul h₀ hm measureReal_nonneg (by positivity)).trans_eq (mul_assoc _ _ _)
  let V := volume.real (physical u T 1 ν r A)
  have h₁ : (A/r^a)^q*V ≤ δ^q := by
    refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_
      (measure_ne_top_of_subset (s := Ioo s T) ?_ measure_Ioo_lt_top.ne)) (by positivity))
      (hh r hp (A/r^a) (by positivity))
    · rintro t ⟨ht',x,hx⟩
      refine ⟨⟨by linarith only [he,ht'.1],ht'.2⟩,x,?_⟩
      rwa [div_mul_cancel₀ _ (by positivity)]
    exact fun t ht' => (show t ∈ Ioo s T from ht'.1)
  have h₂ : A^q*V ≤ δ^q*r^(a*q) := by
    rw [Real.div_rpow hA.le (by positivity),← Real.rpow_mul hp.le,div_mul_eq_mul_div] at h₁
    exact (div_le_iff₀ (by positivity)).mp h₁
  have h₃ := Real.rpow_le_rpow (by positivity) h₀ (sub_nonneg.mpr hq)
  have hv : 0 ≤ V := measureReal_nonneg
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (δ*r^(κ-2))^(q-1))
  rw [show (δ*r^(κ-2))^(q-1)*(δ*(r^(κ-2)*r^ν)) = δ^q*r^(a*q) by
    rw [← mul_assoc δ,← mul_assoc,← Real.rpow_add_one (by positivity : δ*r^(κ-2) ≠ 0),
      sub_add_cancel,Real.mul_rpow hd.le (by positivity),← Real.rpow_mul hp.le,mul_assoc,
      ← Real.rpow_add hp,show (κ-2)*q+ν = a*q by linarith]]
  exact (mul_le_mul_of_nonneg_right h₃ (mul_nonneg hA.le hv)).trans (by
    rw [← mul_assoc,← Real.rpow_add_one hA.ne',sub_add_cancel]; exact h₂)

end LocalFisher
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
