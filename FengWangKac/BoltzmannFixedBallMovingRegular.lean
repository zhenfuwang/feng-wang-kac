import FengWangKac.BoltzmannFixedBallMovingPulse

/-! # Critical weak L1 liminf criterion on geometric scales for square-root translations -/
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
namespace FixedBall
open Fisher.LocalCap
open LocalMass.Interior CriticalBand CapMass
open RibbonPatch (Wide wide_scales plate)
open Partial Relaxation
variable {Y₁ η₁ D₁ D₂ N₁ N₂ P₂ X₂ W₂ U₂ μ₂ q₁ q₂ s₁ s₂ r₂ r₃ a₂ a₃ b₁' c₁ c₂ e₂ e₄ : ℝ}
variable {Ω : Set Velocity} {e₁' e₂' : Direction} {I₁ I₂ : Set ℝ} {S₁ : Set Direction}
variable {B₁ M₁ M₀ a₁ C₁ Z₁ W₀ W₁ b₂ k₂ K₁ H₅ τ₁ : ℝ} {n₂ n₃ k' : ℕ}
variable {O : Orthogonal} {ζ σ' σ₁' σ₂' : Direction} {o z' : Velocity}
local notation "spd" => Boltzmann.speed
open MixedDensity FisherRate RibbonPatch Superlevel
open RadialPressure (MassTest)
open MassWindows
open CriticalBand.Adaptive (Growth)
open LocalFisher LossWindow Appendix.Regularized

theorem moving_regular (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (ht : 0 < T) (h : Moving (Gap (-γ-ν₀)) u T ν₀) :
    Partial.LocallyBounded u T := by
  by_contra hn
  let κ := -γ-ν₀
  have hk : 0 < κ := by unfold κ;linarith
  have hu : κ < 3 := by unfold κ;linarith [S.soft.1,hb.exponent.1]
  obtain ⟨s,hs,a,ha,B,hB,E,hg,h⟩ := h
  obtain ⟨J,hJ,hj⟩ := FixedBall.ratio hu
  have hj' : 0 < J := by linarith
  have ha' := ha.1
  have hb' := one_pos.trans_le hB
  let L := 8*(B*J)^κ
  have hL : 0 < L := by unfold L;positivity
  obtain ⟨d,hd,hh⟩ := MassWindows.duration hl hb hc
  obtain ⟨K₀,h₀⟩ := eventually_atTop.1 (hh T ht hn s hs (a/J) (by positivity))
  let ε := d/(2*L*(B*J)^ν₀)
  have hε : 0 < ε := by unfold ε;positivity
  obtain ⟨A,hA,h₁,h₂⟩ := ((h ε hε).and_eventually ((eventually_gt_atTop (0:ℝ)).and
    (eventually_ge_atTop (K₀/L)))).exists
  obtain ⟨r,hr,t,h₃,h₄,h₅,h₆⟩ := h₀ _ ((div_le_iff₀ hL).mp h₂)
  have hr' := hr.1
  have h₇ := (le_div_iff₀' hj').mp hr.2
  obtain ⟨R,hR,hlo,hhi⟩ := hg _ ⟨by positivity,h₇⟩
  rw [← mul_assoc] at hhi
  have hR₀ := (mul_pos hj' hr').trans_le hlo
  have h₈ : r ≤ 1 := by linarith [ha.2,mul_le_mul_of_nonneg_right hJ hr'.le]
  have hi : Ioo (t-d*r^ν₀/(A*L)) t ⊆ anyCenter (Gap κ) u s T R A := by
    intro z hz
    have hv := sample_gap hl hs.1 hk (mul_pos h₁ hL) ⟨hr',h₈⟩ hJ hj hlo hhi
      (Ioo_subset_Ioo h₄ h₃ hz) (h₅ z (Ioo_subset_Icc_self hz)) (h₆ z hz)
    rw [show A*L/(8*(B*J)^κ) = A from mul_div_cancel_right₀ _ hL.ne'] at hv
    exact hv
  have hv := measureReal_mono (μ:=volume) hi (measure_ne_top_of_subset
    (s:=Ioo s T) (fun _ h => h.1) measure_Ioo_lt_top.ne)
  rw [Real.volume_real_Ioo_of_le (sub_le_self _ (by positivity)),sub_sub_cancel] at hv
  have h₉ := ((mul_le_mul_of_nonneg_left hv h₁.le).trans (hA R hR hR₀)).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hR₀.le hhi hb.exponent.1.le) hε.le)
  rw [Real.mul_rpow (by positivity) hr'.le] at h₉
  unfold ε at h₉
  field_simp at h₉
  <;> linarith

end FixedBall
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
