import FengWangKac.BoltzmannFisherRatePulse

/-! # Weak time control with exponent above one excludes long high peaks -/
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
variable {j q θ₀ c₀ C₀ η₀ r₀ δ₀ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {L₀ A₁ J₀ Y₀ H₁ H₂ H₃ δ₁ : ℝ}
namespace FisherRate
open LocalMass.Interior CriticalBand Sharp.Rosenthal
open LocalFisher LossWindow CapMass
open Appendix.Regularized

/-- A high peak cannot persist for the full time allowed by the growth
estimate at twice its radius. The cutoff in K is independent of r and t. -/
def Exclusion (u : ℝ → Velocity → ℝ) (s T κ ν : ℝ) :=
  ∀ d > (0:ℝ), ∀ᶠ K in atTop, ∀ r ∈ Ioc (0:ℝ) 1,
    ∀ t ≤ T, s ≤ t-d*r^ν/K →
    (∀ z ∈ Ioo (t-d*r^ν/K) t, ∀ R ≥ 2*r, CapMass.path u R z ≤ K*R^κ) →
    ¬ (∀ z ∈ Ioo (t-d*r^ν/K) t, K*r^κ/2 < CapMass.path u r z)

theorem Control.exclusion (hl : S.Limit φ u) (hs : 0 ≤ s)
    (hk : κ < 3) (hq : 1 < q) (h : Control u s T κ ν q α X) :
    Exclusion u s T κ ν := by
  intro d hd
  obtain ⟨J,hJ,he⟩ := choose_ratio hk
  have hj : 0 < J := by linarith
  filter_upwards [eventually_gt_atTop (0:ℝ),large_cost (sub_pos.mpr hq)
    (half_pos hd) (X*J^ν*(8*J^κ)^q)] with K hK hcost
  intro r hr t ht hs₀ hc hp
  have hr' := hr.1
  have hv := h.pulse hl hs hr.1 hr.2 hK hJ he hs₀ (sub_lt_self _ (by positivity)) ht
    (fun z hz => hc z hz _ (mul_le_mul_of_nonneg_right hJ hr.1.le)) hp
  rw [sub_sub_cancel,Real.div_rpow hK.le (by positivity)] at hv
  have h₁ : d ≤ X*J^ν*(8*J^κ)^q*K^(-(q-1)) := by
    rw [neg_sub,Real.rpow_sub hK,Real.rpow_one]
    field_simp at hv ⊢
    linarith only [hv]
  linarith

end FisherRate
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
