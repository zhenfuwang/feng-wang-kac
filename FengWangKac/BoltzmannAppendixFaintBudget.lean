import FengWangKac.BoltzmannAppendixFaintRegions

/-! # Cost of a polynomial loss in either Gaussian region -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
namespace Regularized
namespace Transport
open Higher HigherBernstein Bernstein Decay
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x₀ y₀ z ξ η : Velocity} {h h₀ g₀ f₀ : Velocity → ℝ}
variable {D' U U' V₀ B' σ₀ σ₁ α₀ L₀ L₁ L₂ R₀ t₀ T₀ : ℝ}
variable {k₀ m₀ j₀ : ℕ} {u₀ : ℝ → Velocity → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ} {rates : ℕ → Rate}
variable {stops : ℕ → ℝ} {φ : ℕ → ℕ}
variable {ρ : Measure ℝ} {Λ Λ₀ P₀ : ℝ} {P : Velocity → ℝ} {I : Word} {j₁ j₂ : Fin 3}
variable {V₁ V₂ V₃ X₀ : Velocity} {F₀ F₁ F₂ : Frame} {x₁ x₂ z₀ : Spin} {r₁ r₂ α₁ α₂ N : ℝ}
variable {a₁ a₂ b₁ b₂ : Velocity} {𝒜 𝒝 : Bilinear} {𝒢 ℋ : Covector}
variable {ζ ι D₀ D₁ D₂ G₀ G₁ G₂ A₀ A₁ A₂ : ℝ}

def smallMass (C s : ℝ) (v : Velocity) (x : Spin) :=
  faint C s (partner v x) * spanSize v x ^ 2

theorem smallMass_pos (C s : ℝ) (v : Velocity) (x : Spin) : 0 < smallMass C s v x :=
  mul_pos (faint_pos _ _ _) (pow_pos (span_pos _ _) _)

theorem faint_le_mass (C s : ℝ) (v : Velocity) (x : Spin) :
    faint C s (partner v x) ≤ smallMass C s v x :=
  le_mul_of_one_le_right (faint_pos _ _ _).le (one_le_pow₀ (span_one _ _))

theorem FaintRegion.mass (h : FaintRegion f C s v z₀ θ)
    (hs : 0 < s) (hz : 0 < ζ) (hr : Far ζ θ v) :
    smallMass C s v z₀ ≤ 16 * (faintPrice C s * (ζ^2)⁻¹) * allowance v θ z₀ := by
  have he := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (span_pos _ _).le h.span 2)
    (faint_pos C s (partner v z₀)).le
  rw [smallMass]
  linarith only [he,far_faint hs hz hr C z₀]

theorem Site.principal_small (h : Site v z₀ θ) (hw : Weight f c C s A)
    (hf : FaintRegion f C s v z₀ θ)
    (hp : α ≤ 1 + level C s - log (ratio f v z₀ θ) - siteSaving f C s v z₀ θ) :
    ratio f v z₀ θ * α ≤ (1+heightCost c C s A) * smallMass C s v z₀ := by
  have hh := hw.pair v (post v z₀ θ) (other v z₀ θ)
  have he := mul_le_mul_of_nonneg_left h.squares hw.cost.le
  have ha : α ≤ (1+heightCost c C s A) * spanSize v z₀ ^ 2 := by
    unfold ratio gainRatio siteSaving at hp
    linarith only [hh,hp,he,hw.upper (post v z₀ θ),hw.upper (other v z₀ θ),hw.one v,
      saving_nonneg f C s θ (post v z₀ θ) (other v z₀ θ),sq_nonneg (spanSize v z₀)]
  have hc := hw.cost
  exact (mul_le_mul_of_nonneg_left ha (gainRatio_pos hw _ _ _).le).trans
    ((mul_le_mul_of_nonneg_right hf.gain (by positivity)).trans_eq (by rw [smallMass];ring))

theorem Site.small_form (h : Site v z₀ θ) (hw : Weight f c C s A)
    (hf : FaintRegion f C s v z₀ θ) {X Y H : ℝ}
    (he : Y = ratio f v z₀ θ * H - f (partner v z₀) + X)
    (hp : H ≤ 1 + level C s - log (ratio f v z₀ θ) - siteSaving f C s v z₀ θ)
    (hx : |X| ≤ M * smallMass C s v z₀) :
    Y ≤ (1+heightCost c C s A + M) * smallMass C s v z₀ := by
  linarith only [he,hw.pos (partner v z₀),h.principal_small hw hf hp,(le_abs_self _).trans hx]

theorem Dominated.small (hd : Dominated f C s M v z₀ θ α) (h : Site v z₀ θ)
    (hw : Weight f c C s A) (hf : FaintRegion f C s v z₀ θ) (hm : 0 ≤ M) :
    α ≤ (1+heightCost c C s A + 2*M) * smallMass C s v z₀ := by
  obtain ⟨H,h₁,h₂⟩ := hd
  have he := faint_le_mass C s v z₀
  linarith only [h.principal_small hw hf h₁,h₂,
    mul_le_mul_of_nonneg_left (hf.gain.trans he) hm,
    mul_le_mul_of_nonneg_left ((below_faint hw _).trans he) hm]

end Transport
end Regularized
end Appendix

end FengWangKac.Boltzmann
