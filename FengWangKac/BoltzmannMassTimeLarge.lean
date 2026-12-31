import FengWangKac.BoltzmannMassTimeIntervals

/-! # Eliminating large normalized masses using radial dissipation -/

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

theorem no_large_local (hl : S.Limit φ u) (hf : ∀ y ≥ 0, PositiveDensity (u y))
    (hb : PowerAngles b β ν₀ (π/2) l D) (P₂ : RightPeak.Powers γ ν₀ A)
    (hs : 0 ≤ s) (hT : 0 ≤ T) (hM : 0 < M) (hη : 0 < η) (b₁ : ℝ) :
    ∃ r₀ > (0:ℝ), ∀ r > (0:ℝ), 2*r < r₀ → s+span P₂ (2*r) ≤ T →
      Budget u A b₁ s (s+span P₂ (2*r)) r M → ∀ R ∈ Icc r (2*r), ∀ τ ∈ Icc s (s+span P₂ r),
        CapMass.peak (u τ) R < η*R^2 := by
  let H := 2*M/(η/2)^b₁
  have hH : 0 < H := by unfold H; positivity
  obtain ⟨a',ha',hh⟩ := fits_high P₂ hH
  obtain ⟨d,hd,h⟩ := RadialTrace.persist hl hf hb P₂ hT hH
    (by positivity : 0 < η/(2*exp 1))
  refine ⟨min 1 (min a' d),by positivity,fun r hr hu ht hc R hR τ hτ => ?_⟩
  have hp := hr.trans_le hR.1
  have h₁ := hR.2.trans_lt hu
  have h₂ := h₁.trans_le (min_le_right _ _)
  have h₃ := hs.trans hτ.1
  have hfit := fits P₂ hr hR hτ (hh R ⟨hp,h₂.trans_le (min_le_left _ _)⟩)
  have hs' := hfit.trans ht
  by_contra! hbad
  obtain ⟨w,hw⟩ := detect hl h₃ (hf _ h₃) hp (h₁.le.trans (min_le_left _ _)) hbad
  have htest : H*R^A*(η/2)^b₁ ≤ M*R^A := by
    refine hc R hR τ (H*R^A) (η/2) hτ.1 (by positivity) hfit (by positivity) ?_
    intro t htm
    have hx := mul_le_mul_of_nonneg_left
      (h R ⟨hp,h₂.trans_le (min_le_right _ _)⟩ τ t h₃ htm.1 (htm.2.trans hs')
        (by linarith only [htm.2]) w) (exp_pos 1).le
    have he : exp 1 * (η/(2*exp 1)*R^2) = η*R^2/2 := by
      have := exp_pos 1
      field_simp
    exact ⟨w,by linarith only [hw,hx,he]⟩
  have he : H*(η/2)^b₁ = 2*M := div_mul_cancel₀ _ (by positivity)
  rw [mul_right_comm,he] at htest
  linarith only [htest,show 0 < M*R^A by positivity]

theorem no_large (hl : S.Limit φ u) (hf : ∀ y ≥ 0, PositiveDensity (u y))
    (hb : PowerAngles b β ν₀ (π/2) l D) (P₂ : RightPeak.Powers γ ν₀ A)
    (hs : 0 ≤ s) (hT : 0 ≤ T) (hM : 0 < M) (hη : 0 < η) (b₁ : ℝ) :
    ∃ r₀ > (0:ℝ), ∀ r > (0:ℝ), 2*r < r₀ → s+span P₂ (2*r) ≤ T →
      Budget u A b₁ s T r M → ∀ R ∈ Icc r (2*r), ∀ τ ∈ Icc s (s+span P₂ r),
        CapMass.peak (u τ) R < η*R^2 := by
  obtain ⟨r₀,hr₀,hh⟩ := no_large_local hl hf hb P₂ hs hT hM hη b₁
  refine ⟨r₀,hr₀,fun r hr hu ht hc => hh r hr hu ht ?_⟩
  exact fun R hR τ H X hτ hH hy => hc R hR τ H X hτ hH (hy.trans ht)

end MassTime
end FengWangKac.Boltzmann.Continuation.Viscosity
