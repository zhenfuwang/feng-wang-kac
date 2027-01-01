import FengWangKac.BoltzmannMassLeftGrowth

/-! # An upper drift estimate for the maximum cap mass -/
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

def price (f : Velocity → ℝ) (_P₂ : RightPeak.Powers γ ν₀ A) (G H C : ℝ) :=
  Adaptive.cost γ ν₀ (2+(A-ν₀)) G H C * MassTime.ceiling f ^ 2 / 8

theorem price_pos (hγ : VerySoft γ) (hν : 0 < ν₀)
    (hG : 1 ≤ G) (hC : 1 ≤ C) (H : ℝ) (P₂ : RightPeak.Powers γ ν₀ A)
    (f : Velocity → ℝ) : 0 < price f P₂ G H C := by
  have h := Adaptive.cost_pos hγ hν hG hC H (2+(A-ν₀))
  have h' := MassTime.ceiling_pos f
  unfold price
  positivity

theorem scaled_price (hR : 0 < R) (hK : 0 < K) (P₂ : RightPeak.Powers γ ν₀ A)
    (f : Velocity → ℝ) (G H C : ℝ) :
    Adaptive.cost γ ν₀ (2+(A-ν₀)) G H C*(scale f P₂ K R)^2*R^(2+(A-ν₀))/R^ν₀ =
      8*price f P₂ G H C*(K*R^P₂.p)^(2*P₂.q-1)*(K*R^P₂.p*R^2)/R^A := by
  rw [scale,price,Real.rpow_add hR,Real.rpow_two,Real.rpow_neg hR.le,Real.rpow_sub hR,
    Real.rpow_sub (by positivity : 0 < K*R^P₂.p),Real.rpow_one,mul_comm 2 P₂.q,
    Real.rpow_mul (by positivity : 0 ≤ K*R^P₂.p),Real.rpow_two]
  field_simp

theorem rise (hl : S.Limit φ u) (hf : ∀ y ≥ 0, PositiveDensity (u y))
    (hb : PowerAngles b β ν₀ (π/2) l D) (P₂ : RightPeak.Powers γ ν₀ A)
    (hG : Charges b ν₀ G) (hC : Slope n C) (hH : Tilt n H) (hn : 1 ≤ n)
    (hr : 0 < r) (hK : 1 ≤ K) (hs : r ≤ R) (hu : R ≤ 1)
    (hτ : 0 ≤ τ) (ht : τ ≤ t)
    (hg : ∀ y ∈ Icc τ t, CapMass.Growth (u y) (2*r) K (2+P₂.p)) :
    CapMass.peak (u t) R ≤ CapMass.peak (u τ) R +
      8*price f P₂ G H C*(K*R^P₂.p)^(2*P₂.q-1)*(K*R^P₂.p*R^2)/R^A * (t-τ) := by
  have hR := hr.trans_le hs
  obtain ⟨Q,hQ,hP⟩ := Adaptive.width hb.exponent.1 (2+(A-ν₀)) R
  have ha := mul_pos (show 0 < Q by linarith) hR
  have hv := hb.exponent.1
  rw [← scaled_price hR (one_pos.trans_le hK)]
  apply CapMass.peak_le
  intro y
  have hm := Adaptive.increment hl hb hG (angular_lt P₂) (by linarith [P₂.sub])
    (MassTime.index P₂) hτ ht (fun z hz => growth hl (hτ.trans hz.1) (hf _ (hτ.trans hz.1))
      P₂ hr hK (hg _ hz) hs hu) hC hH hn hQ hP hR hu y
  exact (LocalMass.Kato.InteriorTrace.centered (hl.density _ (hτ.trans ht)) ha hR hn y).trans
    (hm.trans (add_le_add (remote_bound (hl.density _ hτ) ha hR hn y
      (CapMass.sample_peak (hl.density _ hτ) hR)) le_rfl))

end Left
end MassTime
end FengWangKac.Boltzmann.Continuation.Viscosity
