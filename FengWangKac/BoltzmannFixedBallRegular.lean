import FengWangKac.BoltzmannFixedBallObserve

/-! # Every observable stationary concentration is an obstruction to regularity -/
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

variable {F : (Velocity → ℝ) → Velocity → ℝ → ℝ → Prop}

theorem Observe.regular (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (ht : 0 < T)
    (h : Observe F u T ν₀) (hf : Detects F (-γ-ν₀)) : Partial.LocallyBounded u T := by
  by_contra hn
  have hu : -γ-ν₀ ≤ 3 := by linarith [S.soft.1,hb.exponent.1]
  obtain ⟨B,hB,L,hL,hd⟩ := hf
  have hB' := one_pos.trans_le hB
  have hw := one_pos.trans_le (width_one B)
  obtain ⟨δ,hδ,h₀⟩ := FixedBall.singular hl hb hc
  obtain ⟨s,hs,a,ha,h⟩ := h
  obtain ⟨K₀,h₁⟩ := eventually_atTop.1 ((eventually_ge_atTop (1:ℝ)).and
    (h₀ T ht hn s hs (min 1 (a/B)) ⟨lt_min one_pos (by positivity),min_le_left _ _⟩))
  let ε := δ/(262146*L*width B*B^ν₀)
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨A,hA,ha₀,ha₁⟩ := ((h ε hε).and_eventually ((eventually_gt_atTop (0:ℝ)).and
    (eventually_ge_atTop (K₀/L)))).exists
  obtain ⟨hK,r,hr,x,s₀,t,hs₀,hst,ht',he,hm,hx⟩ := h₁ (A*L) ((div_le_iff₀ hL).mp ha₁)
  have hr' := hr.1
  have hi : Ioo s₀ t ⊆ times F u s T (B*r) A x := by
    intro z hz
    have hz' := Ioo_subset_Icc_self hz
    have H₀ := hd (A*L) hK r hr' _ (hm z hz') x (hx z hz')
    rw [mul_div_cancel_right₀ _ hL.ne'] at H₀
    exact ⟨Ioo_subset_Ioo hs₀ ht' hz,H₀⟩
  have hv := measureReal_mono (μ:=volume) hi (measure_ne_top_of_subset
    (s:=Ioo s T) (fun _ h => h.1) measure_Ioo_lt_top.ne)
  rw [Real.volume_real_Ioo_of_le hst.le] at hv
  have hh := elapsed hst.le ⟨hr',hr.2.trans (min_le_left _ _)⟩ (by linarith)
    hu hK hm hl (hs.1.trans hs₀) x
  have h₃ := one_pos.trans_le (width_one (B*r))
  have h₄ := (mul_le_mul_of_nonneg_left hv
    (show 0 ≤ A*width (B*r) by positivity)).trans (hA _
      ⟨by positivity,(le_div_iff₀' hB').mp (hr.2.trans (min_le_right _ _))⟩ x)
  have h₅ := mul_le_mul_of_nonneg_left h₄ (show 0 ≤ 262146*L*width B by positivity)
  have h₆ := mul_le_mul_of_nonneg_right (split_any hB hr')
    (show 0 ≤ A*L*(t-s₀) from mul_nonneg (by positivity) (sub_nonneg.mpr hst.le))
  rw [Real.mul_rpow hB'.le hr'.le,
    show 262146*L*width B*(ε*(B^ν₀*r^ν₀)) = δ*r^ν₀ by unfold ε; field_simp] at h₅
  linarith only [h₅,h₆,hh,he,mul_pos hδ (Real.rpow_pos_of_pos hr' ν₀)]

end FixedBall
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
