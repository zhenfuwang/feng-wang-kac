import FengWangKac.BoltzmannMassLeftHold
import FengWangKac.BoltzmannMassLeftLarge

/-! # Descent by one dyadic scale on a terminal window -/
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

def EndBound (u : ℝ → Velocity → ℝ) (P₂ : RightPeak.Powers γ ν₀ A) (T r K : ℝ) :=
  ∀ t ∈ Icc (0:ℝ) T, T-t ≤ span P₂ r → CapMass.Growth (u t) r K (2+P₂.p)

theorem advance (hl : S.Limit φ u) (hf : ∀ y ≥ 0, PositiveDensity (u y))
    (hb : PowerAngles b β ν₀ (π/2) l D) (P₂ : RightPeak.Powers γ ν₀ A)
    (hs : 0 ≤ s) (hT : 0 ≤ T) (hM : 0 < M) (hb' : b₁ < 2*P₂.q-1) :
    ∃ r₀ > (0:ℝ), ∀ r > (0:ℝ), 2*r < r₀ → s+span P₂ (2*r) ≤ T →
      Budget u A b₁ s T r M → ∀ K ≥ (1:ℝ), EndBound u P₂ T (2*r) K → EndBound u P₂ T r K := by
  obtain ⟨G,hG⟩ := charges hb (angular_lt P₂)
  obtain ⟨H,hH⟩ := Kato.tilt 3
  obtain ⟨C,hC⟩ := slope_exists 3
  have hp := price_pos S.soft hb.exponent.1 hG.size hC.size H P₂ f
  let V := 1/(1+16*price f P₂ G H C)
  have hd : V ∈ Ioc (0:ℝ) 1 :=
    ⟨by unfold V; positivity,(div_le_one (by positivity : 0 < 1+16*price f P₂ G H C)).mpr
      (by linarith only [hp])⟩
  obtain ⟨η,hη,hsmall⟩ := pick_small hd.1 hb' hM
  obtain ⟨r₀,hr₀,hlarge⟩ := exclude_large hl hf hb P₂ hs hT hM hη.1 b₁
  refine ⟨r₀,hr₀,fun r hr hu ht hc K hK hg τ hτ hτ' R hR hs' hR' => ?_⟩
  have hw := span_add P₂ hr
  have hw' : 0 < (2*r)^(exponent P₂) := by positivity
  by_cases h : 2*r ≤ R
  · exact hg τ hτ (by linarith only [hw,hw',hτ']) R hR h hR'
  have hρ : R ∈ Icc r (2*r) := ⟨hs',le_of_not_ge h⟩
  rw [Real.rpow_add hR,Real.rpow_two,mul_comm (R^2),← mul_assoc]
  by_contra! hm
  let X := K*R^P₂.p
  have hk := one_pos.trans_le hK
  have hx : 0 < X := by unfold X; positivity
  have hsτ : s ≤ τ := by linarith only [ht,hw,hw',hτ']
  have hx' : X ≤ η := le_of_mul_le_mul_right
    (hm.le.trans (hlarge _ hr hu hc R hρ τ ⟨hsτ,hτ.2⟩).le) (sq_pos_of_pos hR)
  let d := V * R^A / X^(2*P₂.q-1)
  have hp' := hd.1
  have hd' : 0 < d := by unfold d; positivity
  have hw₁ : T-(τ-d) ≤ span P₂ (2*r) :=
    fits_left P₂ hr hρ hK hd (hx'.trans hη.2) hτ'
  have hw₂ : s ≤ τ-d := by linarith only [ht,hw₁]
  have htest : d * (X/2)^b₁ ≤ M*R^A := by
    refine hc R hρ (τ-d) d (X/2) hw₂ hd' (by linarith only [hτ.2]) (by positivity) ?_
    intro t htm
    have ha := hs.trans (hw₂.trans htm.1)
    have hm' : t ≤ τ := by linarith only [htm.2]
    refine detect hl ha (hf _ ha) hR hR' ?_
    rw [div_mul_eq_mul_div]
    exact hold hl hf hb P₂ hG hC hH (by decide) hr hK hs' hR' ha hm'
      (show τ-t ≤ d by linarith only [htm.1])
      (fun y hy => hg y ⟨ha.trans hy.1,hy.2.trans hτ.2⟩
        (by linarith only [hw₁,htm.1,hy.1])) hm.le
  have he := mul_lt_mul_of_pos_right (hsmall X ⟨hx,hx'⟩) (by positivity : 0 < R^A)
  unfold d at htest
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at htest
  linarith only [he,htest]

end Left
end MassTime
end FengWangKac.Boltzmann.Continuation.Viscosity
