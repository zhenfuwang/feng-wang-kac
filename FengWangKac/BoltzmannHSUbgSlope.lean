import FengWangKac.BoltzmannHSUbgYoung

/-! # Endpoint bounds along the large-speed part of a collision arc -/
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

def rimSlope (ρ : ℝ) (f : Velocity → ℝ) (w : Velocity) (X : Spin) :=
  rim ρ |X.1| (Temporal.slope f (partner w X) * |X.1|)

theorem rimSlope_pre (hf : LogSlice f c C a A L) (hi : Fisher.information f ≤ I)
    (hp : Expected volume (rimPower (2*γ+2) ρ f w) B)
    (hρ : 0 < ρ) (hΛ : 0 < Λ) :
    Expected (spinLaw γ) (rimSlope ρ f w) (Λ*I+Λ⁻¹*B) := by
  let G := fun z : Velocity => rim ρ ‖z‖ (Temporal.slope f (w-z) * ‖z‖)
  have hm : Measurable G :=
    rim_meas _ measurable_id.norm (((slope_continuous hf).measurable.comp
      (measurable_const.sub measurable_id)).mul measurable_id.norm)
  have he : Expected volume (fun z => 4 * energyDensity (amplitude f) (w-z)) I := by
    have hh := (amplitude_energy_int hf).const_mul (4:ℝ)
    exact expectedReflection (f := fun v => 4 * energyDensity (amplitude f) v)
      ⟨hh,by rw [integral_const_mul]; exact hi⟩ w
  have hh : Expected (powerLaw γ) G (Λ*I+Λ⁻¹*B) := by
    rw [powerLaw_expected]
    refine ((he.scale hΛ.le).add (hp.scale (inv_nonneg.mpr hΛ.le))).mono
      ((measurable_id.norm.pow_const _).mul hm)
      (fun _ => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (rim_nn _ _
        (mul_nonneg (slope_nonneg _ _) (norm_nonneg _)))) ?_
    intro z
    simp only [G,rimPower,potential,rim]
    split
    · rename_i h
      have hz := hρ.trans_le h
      have hy := young_slope hf (w-z) (Real.rpow_nonneg hz.le (γ+1)) hΛ
      have hs : (‖z‖^(γ+1))^2 = ‖z‖^(2*γ+2) := by
        rw [← Real.rpow_mul_natCast hz.le, Nat.cast_ofNat]
        ring_nf
      rw [hs,Real.rpow_add hz,Real.rpow_one] at hy
      exact le_trans (by ring_nf; exact le_rfl) hy
    have hn : 0 ≤ energyDensity (amplitude f) (w-z) := by unfold energyDensity; positivity
    rw [mul_zero,mul_zero,add_zero]
    positivity
  simpa only [G,rimSlope,partner,spoke_norm] using spinLaw_expected γ 0 hm hh

theorem rimSlope_post (hf : LogSlice f c C a A L) (hγ : VerySoft γ) (hρ : 0 < ρ)
    (hi : Expected (spinLaw γ) (rimSlope (ρ/2) f w) B)
    (hs : s ∈ Icc (0:ℝ) (π/2)) :
    Expected (spinLaw γ) (fun X => rim ρ |X.1|
      (Temporal.slope f (partner w X - kick s X) * |X.1|)) (4*B) := by
  have hB := (integral_nonneg fun _ => rim_nn _ _
    (mul_nonneg (slope_nonneg _ _) (abs_nonneg _))).trans hi.le
  have hm : Measurable (fun X : Spin => rim ρ |X.1|
      (Temporal.slope f (partner w X - kick s X) * |X.1|)) :=
    rim_meas _ measurable_fst.abs (((slope_continuous hf).measurable.comp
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

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
