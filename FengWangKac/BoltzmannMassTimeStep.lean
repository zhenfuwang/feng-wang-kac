import FengWangKac.BoltzmannMassTimeLarge

/-! # Propagating power growth on an octave with bounded concentration time -/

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

def Bound (u : ℝ → Velocity → ℝ) (P₂ : RightPeak.Powers γ ν₀ A) (s r K : ℝ) :=
  ∀ t ∈ Icc s (s+span P₂ r), Growth (u t) r K (2+P₂.p)

theorem step_local (hl : S.Limit φ u) (hf : ∀ y ≥ 0, PositiveDensity (u y))
    (hb : PowerAngles b β ν₀ (π/2) l D) (P₂ : RightPeak.Powers γ ν₀ A)
    (hs : 0 ≤ s) (hT : 0 ≤ T) (hM : 0 < M) (hb' : b₁ < P₂.q) :
    ∃ r₀ > (0:ℝ), ∀ r > (0:ℝ), 2*r < r₀ → s+span P₂ (2*r) ≤ T →
      Budget u A b₁ s (s+span P₂ (2*r)) r M → ∀ K ≥ (1:ℝ), Bound u P₂ s (2*r) K → Bound u P₂ s r K := by
  obtain ⟨G,hG⟩ := charges hb (angular_lt P₂)
  have hd := delay_mem (cost_nn P₂ hb.exponent.1 S.soft (zero_le_one.trans hG.size) f)
  obtain ⟨η,hη,hsmall⟩ := pick_small hd.1 hb' hM
  obtain ⟨r₀,hr₀,hlarge⟩ := no_large_local hl hf hb P₂ hs hT hM hη.1 b₁
  refine ⟨r₀,hr₀,fun r hr hu ht hc K hK hg τ hτ R hR hs' hR' => ?_⟩
  by_cases h : 2*r ≤ R
  · have hw := span_add P₂ hr
    have hw' : 0 < (2*r)^(exponent P₂) := by positivity
    exact hg τ ⟨hτ.1,hτ.2.trans (by linarith only [hw,hw'])⟩ R hR h hR'
  have hρ : R ∈ Icc r (2*r) := ⟨hs',le_of_not_ge h⟩
  rw [Real.rpow_add hR,Real.rpow_two,mul_comm (R^2),← mul_assoc]
  by_contra! hm
  let X := K*R^P₂.p
  have hk := one_pos.trans_le hK
  have hx : 0 < X := by unfold X; positivity
  have hx' : X ≤ η := (le_of_mul_le_mul_right
    (hm.le.trans (hlarge _ hr hu ht hc R hρ τ hτ).le) (sq_pos_of_pos hR))
  let d := delay f G P₂ * R^A / X^P₂.q
  have hp := hd.1
  have hd' : 0 < d := by unfold d; positivity
  have hw : τ+d ≤ s+span P₂ (2*r) :=
    fits P₂ hr hρ hτ (fits_low P₂ hR hK hd.2)
  have ht' := hs.trans hτ.1
  have htest : d * (X/2)^b₁ ≤ M*R^A := by
    refine hc R hρ τ d (X/2) hτ.1 hd' hw (by positivity) ?_
    intro t htm
    have ha := ht'.trans htm.1
    refine detect hl ha (hf _ ha) hR hR' ?_
    rw [div_mul_eq_mul_div]
    exact hold hl hf hb P₂ hG hr hK hs' hR' (hx'.trans hη.2) ht' htm.1
      (show t-τ ≤ d by linarith only [htm.2])
      (fun y hy => hg y ⟨hτ.1.trans hy.1,hy.2.trans (htm.2.trans hw)⟩) hm.le
  have he := mul_lt_mul_of_pos_right (hsmall X ⟨hx,hx'⟩) (by positivity : 0 < R^A)
  unfold d at htest
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at htest
  linarith only [he,htest]

theorem step (hl : S.Limit φ u) (hf : ∀ y ≥ 0, PositiveDensity (u y))
    (hb : PowerAngles b β ν₀ (π/2) l D) (P₂ : RightPeak.Powers γ ν₀ A)
    (hs : 0 ≤ s) (hT : 0 ≤ T) (hM : 0 < M) (hb' : b₁ < P₂.q) :
    ∃ r₀ > (0:ℝ), ∀ r > (0:ℝ), 2*r < r₀ → s+span P₂ (2*r) ≤ T →
      Budget u A b₁ s T r M → ∀ K ≥ (1:ℝ), Bound u P₂ s (2*r) K → Bound u P₂ s r K := by
  obtain ⟨r₀,hr₀,hh⟩ := step_local hl hf hb P₂ hs hT hM hb'
  refine ⟨r₀,hr₀,fun r hr hu ht hc => hh r hr hu ht ?_⟩
  exact fun R hR τ H X hτ hH hy => hc R hR τ H X hτ hH (hy.trans ht)

end MassTime
end FengWangKac.Boltzmann.Continuation.Viscosity
