import FengWangKac.BoltzmannMismatchResidual

/-! # Retaining the unused part of the spherical gap in Fisher production -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Fisher
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {ξ η z y p₁ p₂ q₁ q₂ : Velocity} {e d₀ e' : Direction} {r' Λ U J₀ B₀ K₀ D₀ : ℝ}
variable {x₀ x₁ x₂ : Event} {m₀ : ℕ} {h : Velocity → ℝ}
variable {P P' : Event → ℝ} {q₀ : Pair} {S₀ : Shell} {F₀ : Frame} {x₃ : Spin}
variable {G₀ G₁ G₂ : Velocity →L[ℝ] ℝ} {ι : Type*} [MeasurableSpace ι] {π₀ : Measure ι}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {φ φ₀ : Velocity → Velocity} {s₀ d₁ d₂ : ℝ} {i₀ : Fin 3}
variable {rates : ℕ → Rate} {χ : Direction → ℝ} {P₀ : Pair → ℝ}
namespace Mismatch

open Approximation
variable {seq : ℕ → Velocity → ℝ}
variable {κ θ₁ ℓ α₀ α₁ ζ ζ₀ : ℝ} {σ₁ : ℕ → ℕ}

theorem integrated (h : SphereGap (unfolded b) Λ) (hγ : γ^2 ≤ 4*Λ)
    (hf : Datum f C a L) (d : ℝ) :
    (∫⁻ x, ENNReal.ofReal (remainder γ f x) ∂(full b d).law) ≤
      ∫⁻ x, ENNReal.ofReal (dissipation f x) ∂(full b d).law := by
  rw [shell_integral b d (measurable_remainder hf γ),shell_integral b d (measurable_dissipation hf)]
  exact lintegral_mono (fun s => mul_le_mul_left' (h.fold.shell hγ hf s) _)

theorem bound (h : SphereGap (unfolded b) Λ) (hg : d^2 ≤ 4*Λ)
    (hf : Datum f C a L) (hb : b.Folded) (hγ : VerySoft γ) :
    (∫ x, remainder d f x - dissipation f x ∂(full b γ).law) ≤ 0 := by
  have hr := integrable hf.slice hb hγ d
  have hd := dissipation_integrable hf hb hγ
  have h₁ := ae_of_all (full b γ).law (remainder_nonneg hf.density d)
  have h₂ := ae_of_all (full b γ).law (dissipation_nonneg hf.density)
  rw [integral_sub hr hd,sub_nonpos]
  apply (ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae h₂)).mp
  rw [ofReal_integral_eq_lintegral_ofReal hr h₁,ofReal_integral_eq_lintegral_ofReal hd h₂]
  exact integrated h hg hf γ

theorem gap (h : SphereGap (unfolded b) Λ) (hk : 0 < κ) (hg : γ^2+κ ≤ 4*Λ)
    (hf : Datum f C a L) (hb : b.Folded) (hγ : VerySoft γ) :
    (∫ x, remainder γ f x - dissipation f x ∂(full b γ).law) + κ * diss b γ f ≤ 0 := by
  have he := Real.sq_sqrt (by positivity : 0 ≤ γ^2+κ)
  have hx := bound h (he.trans_le hg) hf hb hγ
  have hi := dissipation_integrable hf hb hγ
  rw [integral_sub (integrable hf.slice hb hγ _) hi,scale,integral_const_mul,he] at hx
  rw [integral_sub (integrable hf.slice hb hγ γ) hi,scale,integral_const_mul,diss]
  linarith only [hx]

open Center in
theorem production (hf : Datum f C a L) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hγ : VerySoft γ) (hs : SphereGap (unfolded b) Λ) (hk : 0 < κ) (hg : γ^2+κ ≤ 4*Λ) :
    (∫ v, Fisher.potential f v * softQ b γ f v) + κ * Mismatch.diss b γ f / 2 ≤ 0 := by
  have he := fun n => (stepSize_range zero_lt_one n).1
  have hr := tilt_limit b (π/2) γ hb.exponent.1 he (stepSize_limit 1)
  have hc := fun n => hb.tilted_cutoff (he n)
  have h₁ := test_limit hr (potential_test hf) hf.slice hb.folded hc hγ
  have h₂ := law_limit hr ((measurable_remainder hf γ).sub (measurable_dissipation hf))
    (balance_integrable hf hb.folded hγ)
  have h₃ := law_limit hr (measurable_cost hf.slice) (Center.cost_integrable hf.slice hb.folded hγ)
  have h₄ := le_of_tendsto_of_tendsto' (h₁.const_mul 2) (h₂.sub h₃) (fun n =>
    Center.potential hf (tilt_folded hb.folded hb.exponent.1 (he n) _) (hc n) hγ)
  have h₅ := gap hs hk hg hf hb.folded hγ
  have h₆ := Center.diss_nonneg b γ hf.density
  unfold Center.diss at h₆
  unfold balance at h₄
  linarith only [h₄,h₅,h₆]

end Mismatch
end Fisher
end FengWangKac.Boltzmann
