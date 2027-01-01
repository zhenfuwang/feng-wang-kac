import FengWangKac.BoltzmannLocalFisherMixed

/-! # Time exponents from one to infinity for local Fisher control -/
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

theorem mixed_iff (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (ht : 0 < T) (hq : 1 ≤ q) :
    Mixed u T q (-γ-ν₀-2+ν₀/q) ↔ Partial.LocallyBounded u T := by
  have hn := hb.exponent.1
  have hp : 0 < q := one_pos.trans_le hq
  let a := -γ-ν₀-2+ν₀/q
  constructor
  · intro h
    exact (physical_iff hl hb hc ht one_pos).mp (h.to_physical hn hq
      (by rw [add_sub_cancel_left,div_mul_cancel₀ _ hp.ne']))
  intro h ε he
  have h₀ : 2+a ∈ Ico (2:ℝ) 3 := by
    unfold a
    exact ⟨by linarith [div_pos hn hp],by linarith [div_le_self hn.le hq,S.soft.1]⟩
  obtain ⟨s,hs,X,hX,hh⟩ := regular hl hb hc ht h h₀
  let B := 1+4*(X*4^a)
  have hB : 0 < B := by unfold B; positivity
  let s₀ := max s (T-ε/B^q)
  have hs₀ : s₀ < T := max_lt hs.2 (sub_lt_self _ (by positivity))
  refine ⟨s₀,⟨hs.1.le.trans (le_max_left _ _),hs₀⟩,?_⟩
  intro r hr A hA
  let E := {t ∈ Ioo s₀ T | ∃ x : Velocity,
    A*r^a < ∫ v in closedBall x (4*r), field (canonical (u t)) v}
  change A^q*volume.real E ≤ ε
  rcases E.eq_empty_or_nonempty with hz|⟨t,ht',x,hx⟩
  · rw [hz,measureReal_empty,mul_zero]; exact he.le
  have ht₁ : t ∈ Icc s T := ⟨(le_max_left _ _).trans ht'.1.le,ht'.2.le⟩
  have hh₀ := hs.1.le.trans ht₁.1
  have hy := hx.trans_le (lower_ball hl hh₀ (hl.canonical_slice hh₀)
    (Eventually.of_forall (hh t ht₁ (4*r) (by positivity) x)).frequently)
  rw [add_sub_cancel_left,Real.mul_rpow (by norm_num) hr.le,← mul_assoc X,← mul_assoc] at hy
  have ha : A ≤ B := by
    have := lt_of_mul_lt_mul_right hy (Real.rpow_nonneg hr.le _)
    unfold B
    linarith only [this]
  have hm := measureReal_mono (μ := volume) (show E ⊆ Ioo s₀ T from fun _ h' => h'.1)
    measure_Ioo_lt_top.ne
  rw [Real.volume_real_Ioo_of_le hs₀.le] at hm
  have hm' : volume.real E ≤ ε/B^q := by
    linarith only [hm,show T-ε/B^q ≤ s₀ from le_max_right _ _]
  exact (mul_le_mul (Real.rpow_le_rpow hA.le ha hp.le) hm' measureReal_nonneg (by positivity)).trans_eq
    (mul_div_cancel₀ _ (by positivity))

end LocalFisher
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
