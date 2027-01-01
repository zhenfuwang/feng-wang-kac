import FengWangKac.BoltzmannAdaptiveDerivative

/-! # A full dilation step inside the terminal cone -/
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
namespace Adaptive
open Partial
variable {n₂ n₃ n₄ : ℕ} {β₀ γ₂ j₀ l₀ X₁ M₀ M₁ Y₁ Y₂ D₃ θ₁ θ₂ V₀ V₁ P₃ N₃ ε₁ ε₂ : ℝ}

theorem step (hl : S.Limit φ u)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Charges b ν₀ G)
    (hν : ν₀ < 1) (hk : 2 ≤ κ) (he : κ = -(γ+ν₀))
    (hc : 0 < c₀) (hslope : Slope n C) (h₀ : Tilt n H) (hn : 3 ≤ n)
    (hw : Parameters n κ ν₀ (CapMass.nearCost γ G) H C G c₀ P Y δ
      (rate c₀ l ν₀ Y) ε R K A L Q)
    (hr : 0 < r) (hu : 16*L*r ≤ 1) (hq : Q*(R*r) ≤ 1) (hy : 2+‖y‖ ≤ Y)
    (hF : ∀ t ≥ 0, CapMass.LowerBall (u t) c₀)
    (hs₀ : 0 ≤ s₀) (ht : s₀ ≤ T-δ*(R*r)^ν₀) (hT : T ≤ T₀)
    (hm : Cone u κ ν₀ T₀ M) (hM : 1 ≤ M)
    (hbounds : LocalBounds κ ν₀ γ G H M B τ B₀ P δ Q R α)
    (hwin : Window u κ ν₀ τ B₀ T₀) (hb₀ : 1 ≤ B₀)
    (hτ : τ ≤ 1/8) (hcone : T₀-T ≤ r^ν₀/8)
    (h : pressure (u T) (R*r) κ y ≤ B)
    (hh : maximum n (Q*(R*r)) (R*r) y (u T) ≤ ε*(R*r)^κ) :
    maximum n (Q*r) r y (u T) ≤ ε*r^κ := by
  let s := T-δ*(R*r)^ν₀
  let d := rate c₀ l ν₀ Y
  have hd' : 0 < d := rate_pos hc hb.lower_pos hw.geometry.base _
  have hk' : 0 < κ := by linarith
  have hd := hbounds.positive
  have hn' : 1 ≤ n := by omega
  have hK := zero_lt_one.trans_le hw.geometry.band
  have hR := zero_lt_one.trans hw.strict
  have hq' := mul_pos (zero_lt_one.trans_le hw.geometry.wide) hr
  have ha := mul_pos hR hr
  have hε := hw.positive
  have hs : 0 ≤ s := hs₀.trans ht
  have hst : s ≤ T := sub_le_self _ (by positivity)
  have h₁ : T-s = δ*(R*r)^ν₀ := sub_sub_cancel T _
  have h₂₀ : T₀-s ≤ (R*r)^ν₀/4 := by
    have h' := Real.rpow_le_rpow hr.le (le_mul_of_one_le_left hr.le hw.geometry.radius)
      hb.exponent.1.le
    linarith only [hcone,h₁,h',mul_le_mul_of_nonneg_right (hbounds.duration.trans hτ)
      (Real.rpow_nonneg ha.le ν₀)]
  have h₂₁ := fun z (hz : z ∈ Icc s T₀) => hm (R*r) ha z ⟨hs.trans hz.1,hz.2⟩
    (by linarith only [hz.1,h₂₀])
  have hstrip := strip hbounds h₂₁ hwin hk' hb₀ hw.geometry.wide hw.geometry.radius
    ha hT le_rfl hs h₂₀ h
  have hm' := fun z (hz : z ∈ Icc s T) => h₂₁ z (Icc_subset_Icc le_rfl hT hz)
  have h₂ := step_ae hl hb hg hν hk he hc hslope h₀ hn hw hr hu hq hy hF hs h₁ hm' hM
    hbounds hstrip hh
  have hsub : Icc s T ⊆ Ici (0:ℝ) := fun t ht => hs.trans ht.1
  refine CapMass.wait_bound hst ((evolution_lip hl hq' hr hn' y).mono hsub)
    (fun t ht => evolution_bound hl hq' hr hn' (hsub ht) y)
    (by unfold speed; change 0 ≤ d/2*K^(-ν₀)/r^ν₀; positivity) (by positivity) h₂ ?_
  have h₃ := remote_bound (hl.density s hs) hq' hr hn' y
    ((hm' s ⟨le_rfl,hst⟩).envelope hr hw.geometry.radius hbounds.mass)
  have h₄ : speed d K ν₀ r*(T-s) = d/2*K^(-ν₀)*δ*R^ν₀ := by
    rw [h₁,speed,Real.mul_rpow hR.le hr.le]
    field_simp
  change exp (-(speed d K ν₀ r*(T-s))) * _ ≤ _
  rw [h₄]
  exact (mul_le_mul_of_nonneg_left h₃ (exp_pos _).le).trans
    ((mul_assoc _ _ _).symm.trans_le
      (mul_le_mul_of_nonneg_right hw.initial (Real.rpow_nonneg hr.le _)))

end Adaptive
end CriticalBand
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
