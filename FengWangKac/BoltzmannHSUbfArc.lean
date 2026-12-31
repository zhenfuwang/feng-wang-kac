import FengWangKac.BoltzmannHSUbeDraw

/-! # Control of angular variation by a translated gradient potential -/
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

theorem gain_upper_expected {F G : Spin → ℝ} {T : Spin → Spin}
    (hT : MeasurePreserving T (spinLaw γ) (ENNReal.ofReal K • spinLaw γ))
    (hi : Expected (spinLaw γ) F B) (hm : Measurable G)
    (hn : ∀ X, 0 ≤ G X) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hb : ∀ X, G X ≤ C * F (T X)) :
    Expected (spinLaw γ) G (C*(K*B)) := by
  have hj := hi.integrable.smul_measure (c := ENNReal.ofReal K) ENNReal.ofReal_ne_top
  have he := integral_preserving hT hj.aestronglyMeasurable
  rw [integral_smul_measure,smul_eq_mul,ENNReal.toReal_ofReal hK] at he
  have hx : Expected (spinLaw γ) (fun X => F (T X)) (K*B) :=
    ⟨hT.integrable_comp_of_integrable hj,he.trans_le (mul_le_mul_of_nonneg_left hi.le hK)⟩
  exact (hx.scale hC).mono hm hn hb

/-- A first-order estimate centered at a frozen collision partner. -/
def GradientCost (γ : ℝ) (f : Velocity → ℝ) (B : ℝ) :=
  ∀ w : Velocity, Expected volume (fun z => ‖z‖^(γ+1) * ‖fderiv ℝ f (w-z)‖) B

theorem gradient_pre (hf : ContDiff ℝ 1 f) (hγ : VerySoft γ) (hg : GradientCost γ f B) (w : Velocity) :
    Expected (spinLaw γ) (fun X => Temporal.slope f (partner w X) * |X.1|) B := by
  let F := fun z : Velocity => Temporal.slope f (w-z) * ‖z‖
  have hm : Measurable F := (((hf.continuous_fderiv le_rfl).norm.measurable.comp
    (measurable_const.sub measurable_id))).mul measurable_id.norm
  have hi : Expected (powerLaw γ) F B := by
    rw [powerLaw_expected]
    have he : (fun z => ‖z‖ ^ γ * F z) = fun z => ‖z‖^(γ+1) * ‖fderiv ℝ f (w-z)‖ := by
      funext z
      simp only [F,Temporal.slope]
      rcases (norm_nonneg z).eq_or_lt with h|h
      · rw [← h,Real.zero_rpow (show γ+1 ≠ 0 by linarith [hγ.2])]
        ring
      rw [Real.rpow_add h,Real.rpow_one]
      ring
    rw [he]
    exact hg w
  simpa only [F,spoke_norm,partner] using spinLaw_expected γ 0 hm hi

theorem bend_arc (hf : ContDiff ℝ 1 f) (w : Velocity) (s : ℝ) (X : Spin) :
    bend f w s X ≤ ∫ r in uIoc 0 s, Temporal.slope f (partner w X - kick r X) * |X.1| := by
  have hc : Continuous (fun r => partner w X - kick r X) :=
    continuous_const.sub (continuous_kick continuous_id continuous_const)
  have hp := (hf.continuous_fderiv le_rfl).norm.comp hc
  have he : ∀ r, ∃ d, HasDerivAt (fun t => f (partner w X - kick t X)) d r ∧
      ‖d‖ ≤ ‖fderiv ℝ f (partner w X - kick r X)‖ * |X.1| := by
    intro r
    have hd := hf.differentiable le_rfl
    have hw := (hd (partner w X - kick r X)).hasFDerivAt.comp_hasDerivAt r
      ((kick_derivative X r).const_sub (partner w X))
    refine ⟨_,hw,((fderiv ℝ f _).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))⟩
    rw [norm_neg,norm_smul,spoke_norm,Real.norm_eq_abs,abs_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)]
    linarith [abs_nonneg X.1]
  have hh := fundamental (hp.mul continuous_const) he s
  simpa only [bend,Temporal.slope,show kick 0 X = 0 by simp [kick],sub_zero] using hh

theorem gradient_post (hf : ContDiff ℝ 1 f) (hγ : VerySoft γ)
    (hg : GradientCost γ f B) (w : Velocity) (hs : s ∈ Icc (0:ℝ) (π/2)) :
    Expected (spinLaw γ) (fun X => Temporal.slope f (partner w X - kick s X) * |X.1|) (4*B) := by
  have hi := gradient_pre hf hγ hg w
  have hB := (integral_nonneg (fun _ => mul_nonneg (slope_nonneg _ _) (abs_nonneg _))).trans hi.le
  rcases hs.1.eq_or_lt with he|he
  · subst s
    simpa only [kick,sub_self,smul_zero,sub_zero] using hi.trans (show B ≤ 4*B by linarith)
  have ha : FoldAngle s := ⟨he,hs.2⟩
  obtain ⟨T,hT,hr,_,hP⟩ := gain_transform ha.half_pos γ
  have hm : Continuous (fun X : Spin => Temporal.slope f (partner w X - kick s X) * |X.1|) :=
    (((hf.continuous_fderiv le_rfl).norm).comp
      ((continuous_partner continuous_const continuous_id).sub
        (continuous_kick continuous_const continuous_id))).mul continuous_fst.abs
  refine (gain_upper_expected hT hi hm.measurable (fun _ => mul_nonneg (slope_nonneg _ _)
    (abs_nonneg _)) (zero_le_one.trans (ha.gain_ge hγ)) zero_le_two ?_).trans ?_
  · intro X
    rw [hr,hP,abs_mul,abs_of_pos ha.half_pos]
    have hh := mul_le_mul_of_nonneg_right ha.half_lower
      (mul_nonneg (slope_nonneg f (partner w X - kick s X)) (abs_nonneg X.1))
    linarith only [hh]
  linarith only [mul_le_mul_of_nonneg_right (ha.gain_le hγ) hB]

theorem gradient_bend (hf : ContDiff ℝ 1 f) (hγ : VerySoft γ)
    (hg : GradientCost γ f B) (w : Velocity) (hs : FoldAngle s) :
    Expected (spinLaw γ) (bend f w s) (4*B*s) := by
  have hm : Continuous (fun z : ℝ × Spin =>
      Temporal.slope f (partner w z.2 - kick z.1 z.2) * |z.2.1|) :=
    ((hf.continuous_fderiv le_rfl).norm.comp
      ((continuous_partner continuous_const continuous_snd).sub
        (continuous_kick continuous_fst continuous_snd))).mul continuous_snd.fst.abs
  have hh := Fisher.Temporal.interval (P := fun z =>
      Temporal.slope f (partner w z.2 - kick z.1 z.2) * |z.2.1|) (s := 0) (t := s)
    hm.measurable (fun _ => mul_nonneg (slope_nonneg _ _) (abs_nonneg _))
    (ν := spinLaw γ) (K := 4*B) (fun r hr => gradient_post hf hγ hg w (by
      rw [uIcc_of_le hs.1.le] at hr
      exact ⟨hr.1,hr.2.trans hs.2⟩))
  rw [zero_sub,abs_neg,abs_of_pos hs.1] at hh
  exact hh.mono (bend_meas hf.continuous.measurable _ _)
    (fun _ => abs_nonneg _) (bend_arc hf w s)

theorem GradientCost.turns (hg : GradientCost γ f B) (hf : ContDiff ℝ 1 f)
    (hb : FirstMoment b) (hγ : VerySoft γ) :
    Turns b γ f (4*B*moment b) := by
  intro w
  refine ⟨fun s => 4*B*s,⟨hb.first.const_mul _,?_⟩,?_⟩
  · rw [integral_const_mul,ClassicalUpgrade.moment]
  exact (angleMeasure_range hb.folded).mono fun _ => gradient_bend hf hγ hg w

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
