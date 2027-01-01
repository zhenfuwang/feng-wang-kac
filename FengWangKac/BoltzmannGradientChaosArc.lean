import FengWangKac.BoltzmannSharpTransferTime

/-! # Truncated angular variation for a continuously differentiable density -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology InnerProductSpace ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
open Fisher Fisher.Temporal JointEntropyPair Sharp Sums Appendix LongTime
open Appendix.ClassicalUpgrade

variable {c C a A L B K M R U T t s d δ ε τ γ l D ν₀ κ η ρ θ Λ H I : ℝ}
variable {f g h ψ ϕ : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n m r k j : ℕ} {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {W : Rate} {α q x y z F G r₀ : ℝ}
variable {X : Spin} {P : Spin × Velocity → ℝ} {p : Pair} {e : Event}
variable {Z Φ : ℝ → ℝ}
variable {J : ℝ} {W' : Rate} {E : Event → ℝ}

open ParticleFI ParticleFI.Marginal KacFisherPropagation
variable {seq : ℕ → Velocity → ℝ} {ρ₀ : ℝ}
variable {U₀ : ∀ k, ℝ → Configuration k → ℝ} {r₁ : ℕ → ℝ}
variable {P₀ Q₀ : Configuration k → ℝ} {Y : ∀ k, Configuration k → ℝ}
variable {F₁ : ℕ → Configuration k → ℝ} {i j₁ : Fin k}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {Λ₀ : DeFinetti Y I} {σ : Direction}
variable {P₁ : Configuration (k+1) → ℝ} {i₁ : Fin (k+1)} {V : Configuration k}

variable {Φ₁ Φ₂ Q Z₁ : ℝ → ℝ} {p₀ : Polynomial ℝ}
variable {A₀ : Mixture b γ f I U₀}
variable {τ₀ a₀ a₁ q₀ q₁ r₂ r₃ : ℝ}
variable {a₀' a₁' q₀' q₁' : Velocity → ℝ} {V₁ : ℝ → Velocity → ℝ}
variable {χ : ℝ → ℝ → ℝ}
variable {A₁ : Velocity → ℝ}

open Fluctuation

variable {K₀ K₁ L₁ B₁ E₁ : ℝ}
variable {D₀ : Parameters γ κ n} {D₁ : ℕ → Parameters γ κ n}
variable {B₂ E₂ : ℝ → ℝ} {X₁ : ℕ → ℝ → ℝ}
open Continuation.PairLimit
namespace GradientChaos
variable {G₀ : Velocity → Velocity} {P₃ Q₃ Y₀ A₃ α₃ σ₀ : ℝ}
open Sharp.Sobolev

theorem post (hf : ContDiff ℝ 1 f) (hγ : VerySoft γ) (hρ : 0 < ρ)
    (hi : Expected (spinLaw γ) (rimSlope (ρ/2) f w) B)
    (hs : s ∈ Icc (0:ℝ) (π/2)) :
    Expected (spinLaw γ) (fun X => rim ρ |X.1|
      (Temporal.slope f (partner w X - kick s X) * |X.1|)) (4*B) := by
  have hB := (integral_nonneg fun _ => rim_nn _ _
    (mul_nonneg (slope_nonneg _ _) (abs_nonneg _))).trans hi.le
  have hm : Measurable (fun X : Spin => rim ρ |X.1|
      (Temporal.slope f (partner w X - kick s X) * |X.1|)) :=
    rim_meas _ measurable_fst.abs ((((hf.continuous_fderiv le_rfl).norm).measurable.comp
      ((continuous_partner continuous_const continuous_id).sub
        (continuous_kick continuous_const continuous_id)).measurable).mul measurable_fst.abs)
  have hn (X : Spin) := rim_nn ρ |X.1|
    (mul_nonneg (slope_nonneg f (partner w X - kick s X)) (abs_nonneg X.1))
  have hl : 1/2 ≤ cos (s/2) ∧ 0 < cos (s/2) ∧ 1 ≤ gainFactor γ s ∧ gainFactor γ s ≤ 2 := by
    rcases hs.1.eq_or_lt with he|he
    · subst s
      norm_num [gainFactor]
    have ha : FoldAngle s := ⟨he,hs.2⟩
    exact ⟨ha.half_lower,ha.half_pos,ha.gain_ge hγ,ha.gain_le hγ⟩
  obtain ⟨T,hT,hr,_,hP⟩ := gain_transform hl.2.1 γ
  refine (gain_upper_expected hT hi hm hn (zero_le_one.trans hl.2.2.1) zero_le_two ?_).trans ?_
  · intro X
    rw [rimSlope,hP,hr,abs_mul,abs_of_pos hl.2.1]
    by_cases hh : ρ ≤ |X.1|
    · have hk : ρ/2 ≤ cos (s/2)*|X.1| := by
        linarith only [mul_le_mul hl.1 hh hρ.le hl.2.1.le]
      rw [rim,rim,if_pos hh,if_pos hk]
      linarith only [mul_le_mul_of_nonneg_right hl.1
        (mul_nonneg (slope_nonneg f (partner w X - kick s X)) (abs_nonneg X.1))]
    rw [rim,if_neg hh]
    exact mul_nonneg zero_le_two (rim_nn _ _ (mul_nonneg (slope_nonneg _ _)
      (mul_nonneg hl.2.1.le (abs_nonneg _))))
  linarith only [mul_le_mul_of_nonneg_right hl.2.2.2 hB]

theorem turn (hf : ContDiff ℝ 1 f) (hγ : VerySoft γ)
    (hρ : 0 < ρ) (hs : FoldAngle s)
    (hi : Expected (spinLaw γ) (rimSlope (ρ/2) f w) B) :
    Expected (spinLaw γ) (rimBend ρ f w s) (4*B*s) := by
  let G := fun z : ℝ × Spin => rim ρ |z.2.1|
    (Temporal.slope f (partner w z.2 - kick z.1 z.2) * |z.2.1|)
  have hm : Measurable G :=
    rim_meas _ measurable_snd.fst.abs ((((hf.continuous_fderiv le_rfl).norm).measurable.comp
      ((continuous_partner continuous_const continuous_snd).sub
        (continuous_kick continuous_fst continuous_snd)).measurable).mul measurable_snd.fst.abs)
  have hn (z : ℝ × Spin) : 0 ≤ G z :=
    rim_nn _ _ (mul_nonneg (slope_nonneg _ _) (abs_nonneg _))
  have hh := Fisher.Temporal.interval (s := 0) (t := s) hm hn
    (ν := spinLaw γ) (K := 4*B) (fun r hr => post hf hγ hρ hi (by
      rw [uIcc_of_le hs.1.le] at hr
      exact ⟨hr.1,hr.2.trans hs.2⟩))
  rw [zero_sub,abs_neg,abs_of_pos hs.1] at hh
  refine hh.mono (rimBend_meas hf.continuous.measurable _ _ _)
    (fun _ => rim_nn _ _ (abs_nonneg _)) (fun X => ?_)
  by_cases h : ρ ≤ |X.1|
  · simpa only [rimBend,G,rim,if_pos h] using bend_arc hf w s X
  rw [rimBend,rim,if_neg h]
  exact integral_nonneg fun _ => hn _

end GradientChaos
end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
