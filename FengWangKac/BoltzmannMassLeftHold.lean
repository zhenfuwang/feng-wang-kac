import FengWangKac.BoltzmannMassLeftMotion

/-! # Backward persistence of small cap concentrations -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace MassTime
open RightPeak CapMass LocalMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ₀ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
open Partial Comparison
variable {b' : Angular} {γ₂ τ₁ Y₀ Z₀ j₀ : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {F₁ G₁ : Ω → ℝ}
variable {p₁ p₂ α₁ θ₁ J₁ K₁ M₁ q₁ h δ₁ z₁ z₂ : ℝ} {Z₁ : ℝ → ℝ}
variable {χ η₁ a₁ ℓ z₀' X₁ J₂ θ₂ ι₁ ι₂ P₁ : ℝ} {ξ₁ : Velocity}
open Partial.Smoothing
variable {P₂ : RightPeak.Powers γ ν₀ A}
variable {P₃ : ℕ → ℝ} {d₂ b₁ V W₁ E Q Y₁ K₂ L₀ L₁ : ℝ}
namespace Left
open LocalMass.Kato LocalMass.Kato.InteriorTrace
open LocalMass.Kato.InteriorTrace.CriticalBand
variable {c₁ c₂ d₃ t₁ r₁ N₁ B₁ P₄ Y₂ : ℝ}

theorem hold (hl : S.Limit φ u) (hf : ∀ y ≥ 0, PositiveDensity (u y))
    (hb : PowerAngles b β ν₀ (π/2) l D) (P₂ : RightPeak.Powers γ ν₀ A)
    (hG : Charges b ν₀ G) (hC : Slope n C) (hH : Tilt n H) (hn : 1 ≤ n)
    (hr : 0 < r) (hK : 1 ≤ K) (hs : r ≤ R) (hu : R ≤ 1)
    (hτ : 0 ≤ τ) (ht : τ ≤ t)
    (hwait : t-τ ≤ 1/(1+16*price f P₂ G H C) * R^A / (K*R^P₂.p)^(2*P₂.q-1))
    (hg : ∀ y ∈ Icc τ t, CapMass.Growth (u y) (2*r) K (2+P₂.p))
    (hm : K*R^P₂.p*R^2 ≤ CapMass.peak (u t) R) :
    K*R^P₂.p*R^2 / 2 ≤ CapMass.peak (u τ) R := by
  have hR := hr.trans_le hs
  have hk := one_pos.trans_le hK
  have hc := price_pos S.soft hb.exponent.1 hG.size hC.size H P₂ f
  have ha := spent hc.le (by positivity : 0 < K*R^P₂.p) hR hwait
  have hh := rise hl hf hb P₂ hG hC hH hn hr hK hs hu hτ ht hg
  linarith only [ha,hm,hh]

theorem fits_left (P₂ : RightPeak.Powers γ ν₀ A)
    (hr : 0 < r) (hR : R ∈ Icc r (2*r))
    (hK : 1 ≤ K) (hd : d ∈ Ioc (0:ℝ) 1)
    (hx : K*R^P₂.p ≤ 1) (hτ : T-τ ≤ span P₂ r) :
    T-(τ-d*R^A/(K*R^P₂.p)^(2*P₂.q-1)) ≤ span P₂ (2*r) := by
  have h := hr.trans_le hR.1
  have hk := one_pos.trans_le hK
  have h₀ := hd.1
  have hw := div_le_div_of_nonneg_left (by positivity : 0 ≤ d*R^A)
    (by positivity : 0 < (K*R^P₂.p)^P₂.q)
    (Real.rpow_le_rpow_of_exponent_ge (by positivity) hx
      (by linarith only [P₂.qsub] : 2*P₂.q-1 ≤ P₂.q))
  rw [← span_add P₂ hr]
  rw [sub_sub_eq_add_sub,add_sub_right_comm]
  exact add_le_add hτ (hw.trans ((fits_low P₂ h hK hd.2).trans
    (Real.rpow_le_rpow h.le hR.2 (exponent_pos P₂).le)))

end Left
end MassTime
end FengWangKac.Boltzmann.Continuation.Viscosity
