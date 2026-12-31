import FengWangKac.BoltzmannStabilityKernel
import FengWangKac.BoltzmannHSEjForced
import FengWangKac.BoltzmannAppendixRegularPath

/-! # A uniform perturbation tolerance depending only on the reference path -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w z : Velocity}
variable {P : Velocity →L[ℝ] Velocity →L[ℝ] ℝ}
variable {ι : Type*} {b : Angular} {β : ℝ → ℝ}
variable {u q : ℝ → Velocity → ℝ} {h : Velocity → ℝ}
variable {x y p : Velocity} {L' C' A' a' c' K' α θ Λ U : ℝ}
variable {seq seq' : ℕ → Velocity → ℝ} {H : ℝ → ℝ} {times : ℕ → ℝ}
variable {n k j : ℕ} {p₀ p₁ p₂ : Pair} {σ : Direction} {W : Rate} {e : Direction}
variable {X Y x₀ x₁ x₂ y₀ y₁ y₂ z₀ z₁ s₀ s₁ m q₀ a₀ b₀ d₀ : ℝ} {x₃ : Spin}
variable {F G : Pair → ℝ} {H₀ : Event → ℝ} {S : Set Velocity} {μ : Measure Velocity}
variable {t ρ η κ μ₀ χ ζ τ₀ θ₀ θ₁ a₁ δ₀ δ₁ e₀ e₁ : ℝ}
namespace Stability

variable {γ₀ γ₁ γ₂ : ℝ}

open Decay

/-- Residual measured with the reference density in both collision slots. -/
def Residual (b : Angular) (γ γ₁ : ℝ) (q : ℝ → Velocity → ℝ) (T δ : ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, velocityL1 (collision (full b γ) (q t) (q t))
    (collision (full b γ₁) (q t) (q t)) ≤ δ

theorem mixed_le (hq : Path b γ₁ q T M) (hb : b.Folded) (hγ : VerySoft γ)
    (hγ₀ : VerySoft γ₀) (he : γ₀ ≤ γ) (ht : t ∈ Icc 0 T) :
    MixedBound (full b γ) (q t) (mixedPrice b γ₀ M) := by
  intro g D hg
  have hs := hq.second _ ht
  exact (mixed hs (hq.nonneg _ ht) hb hγ g D hg).trans
    (mul_le_mul_of_nonneg_right (price_le hγ hγ₀ he hs.nonneg b)
      (integral_nonneg fun _ => abs_nonneg _))

theorem distance (hq : Path b γ₁ q T M) (hb : b.Folded)
    (hγ₁ : VerySoft γ₁) (hγ₀ : VerySoft γ₀) (hε : 0 < ε) :
    ∃ δ > 0, ∀ ⦃γ τ L : ℝ⦄ ⦃u : ℝ → Velocity → ℝ⦄, VerySoft γ → γ₀ ≤ γ →
      Residual b γ γ₁ q T δ → Path b γ u τ L → τ ≤ T →
      velocityL1 (u 0) (q 0) ≤ δ → ∀ t ∈ Icc 0 τ, velocityL1 (u t) (q t) ≤ ε := by
  let K := mixedPrice b γ₀ M
  have hk : 0 ≤ K := mixedPrice_nonneg b γ₀ (hq.second 0 (left_mem_Icc.mpr hq.time)).nonneg
  have hT := hq.time
  let δ := ε / ((1+T)*exp (K*T))
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨δ,hd,?_⟩
  intro γ τ L u hγ he hf hu hτ hi t ht
  have ht' := ht.2.trans hτ
  have hh := (hu.restrict ht).forced (hq.restrict ⟨ht.1,ht'⟩) hb hγ hγ₁ hk
    (fun _ hy => mixed_le hq hb hγ hγ₀ he ⟨hy.1,hy.2.trans ht'⟩)
    hd.le (fun _ hy => hf _ ⟨hy.1,hy.2.trans ht'⟩)
  refine hh.trans ?_
  calc
    _ ≤ (δ + δ*T)*exp (K*T) :=
      mul_le_mul (add_le_add hi (mul_le_mul_of_nonneg_left ht' hd.le))
        (exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht' hk))
        (exp_pos _).le (by positivity)
    _ = δ * ((1+T)*exp (K*T)) := by ring
    _ = ε := div_mul_cancel₀ _ (by positivity)

end Stability
end Continuation
end FengWangKac.Boltzmann
