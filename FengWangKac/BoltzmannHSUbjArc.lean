import FengWangKac.BoltzmannHSUbjPrice

/-! # The discarded low-speed part of a fixed-angle transfer -/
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

def lowSlope (ρ : ℝ) (g : Velocity → ℝ) (w : Velocity) (X : Spin) :=
  innerCut ρ |X.1| (Temporal.slope g (partner w X) * |X.1|)

theorem lowSlope_pre (hg : LogSlice g c C a A L) (hγ : VerySoft γ)
    (hρ : 0 < ρ) (w : Velocity) :
    Expected (spinLaw γ) (lowSlope ρ g w) (ρ^(γ+3)*slopePrice g w) := by
  let G := fun z : Velocity => innerCut ρ ‖z‖ (Temporal.slope g (w-z) * ‖z‖)
  have hm : Measurable G :=
    innerCut_meas _ measurable_id.norm (((slope_continuous hg).measurable.comp
      (measurable_const.sub measurable_id)).mul measurable_id.norm)
  have hh : Expected (powerLaw γ) G (ρ^(γ+3)*slopePrice g w) := by
    rw [powerLaw_expected]
    refine ((slopePrice_integrable hg w).scale (Real.rpow_nonneg hρ.le _)).mono
      ((measurable_id.norm.pow_const _).mul hm)
      (fun _ => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (innerCut_nn _ _
        (mul_nonneg (slope_nonneg _ _) (norm_nonneg _)))) ?_
    intro z
    have hq := innerCut_power (show -2 ≤ γ+1 by linarith [hγ.1])
      (show γ+1 < 0 by linarith [hγ.2]) hρ (norm_nonneg z) (slope_nonneg g (w-z))
    rw [show γ+1-(-2) = γ+3 by ring] at hq
    refine le_trans ?_ hq
    simp only [G,innerCut]
    split
    · rcases (norm_nonneg z).eq_or_lt with h|h
      · rw [← h,Real.zero_rpow (show γ+1 ≠ 0 by linarith [hγ.2])]
        simp
      rw [Real.rpow_add h,Real.rpow_one]
      exact le_of_eq (by ring)
    simp
  simpa only [G,lowSlope,partner,spoke_norm] using spinLaw_expected γ 0 hm hh

theorem lowSlope_post (hf : LogSlice f c C a A L) (hγ : VerySoft γ)
    (hi : Expected (spinLaw γ) (lowSlope ρ f w) B)
    (hs : s ∈ Icc (0:ℝ) (π/2)) :
    Expected (spinLaw γ) (fun X => innerCut ρ |X.1|
      (Temporal.slope f (partner w X - kick s X) * |X.1|)) (4*B) := by
  have hB := (integral_nonneg fun _ => innerCut_nn _ _
    (mul_nonneg (slope_nonneg _ _) (abs_nonneg _))).trans hi.le
  have hm : Measurable (fun X : Spin => innerCut ρ |X.1|
      (Temporal.slope f (partner w X - kick s X) * |X.1|)) :=
    innerCut_meas _ measurable_fst.abs (((slope_continuous hf).measurable.comp
      ((continuous_partner continuous_const continuous_id).sub
        (continuous_kick continuous_const continuous_id)).measurable).mul measurable_fst.abs)
  have hn (X : Spin) := innerCut_nn ρ |X.1|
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
    rw [lowSlope,hP,hr,abs_mul,abs_of_pos hl.2.1]
    by_cases hh : |X.1| ≤ ρ
    · have hk : cos (s/2)*|X.1| ≤ ρ := by
        exact (mul_le_of_le_one_left (abs_nonneg _) (Real.cos_le_one _)).trans hh
      rw [innerCut,innerCut,if_pos hh,if_pos hk]
      linarith only [mul_le_mul_of_nonneg_right hl.1
        (mul_nonneg (slope_nonneg f (partner w X - kick s X)) (abs_nonneg X.1))]
    rw [innerCut,if_neg hh]
    exact mul_nonneg zero_le_two (innerCut_nn _ _ (mul_nonneg (slope_nonneg _ _)
      (mul_nonneg hl.2.1.le (abs_nonneg _))))
  linarith only [mul_le_mul_of_nonneg_right hl.2.2.2 hB]

def lowBend (ρ : ℝ) (f : Velocity → ℝ) (w : Velocity) (s : ℝ) (X : Spin) :=
  innerCut ρ |X.1| (bend f w s X)

theorem lowBend_meas (hf : Measurable f) (w : Velocity) (ρ s : ℝ) :
    Measurable (lowBend ρ f w s) :=
  innerCut_meas _ measurable_fst.abs (bend_meas hf w s)

theorem lowBend_bound (hf : LogSlice f c C a A L) (hγ : VerySoft γ)
    (hs : FoldAngle s)
    (hi : Expected (spinLaw γ) (lowSlope ρ f w) B) :
    Expected (spinLaw γ) (lowBend ρ f w s) (4*B*s) := by
  let G := fun z : ℝ × Spin => innerCut ρ |z.2.1|
    (Temporal.slope f (partner w z.2 - kick z.1 z.2) * |z.2.1|)
  have hm : Measurable G :=
    innerCut_meas _ measurable_snd.fst.abs (((slope_continuous hf).measurable.comp
      ((continuous_partner continuous_const continuous_snd).sub
        (continuous_kick continuous_fst continuous_snd)).measurable).mul measurable_snd.fst.abs)
  have hn (z : ℝ × Spin) : 0 ≤ G z :=
    innerCut_nn _ _ (mul_nonneg (slope_nonneg _ _) (abs_nonneg _))
  have hh := Fisher.Temporal.interval (s := 0) (t := s) hm hn
    (ν := spinLaw γ) (K := 4*B) (fun r hr => lowSlope_post hf hγ hi (by
      rw [uIcc_of_le hs.1.le] at hr
      exact ⟨hr.1,hr.2.trans hs.2⟩))
  rw [zero_sub,abs_neg,abs_of_pos hs.1] at hh
  refine hh.mono (lowBend_meas hf.continuous.measurable _ _ _)
    (fun _ => innerCut_nn _ _ (abs_nonneg _)) (fun X => ?_)
  by_cases h : |X.1| ≤ ρ
  · simpa only [lowBend,G,innerCut,if_pos h] using bend_arc (LongTime.slice_c1 hf) w s X
  rw [lowBend,innerCut,if_neg h]
  exact integral_nonneg fun _ => hn _

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
