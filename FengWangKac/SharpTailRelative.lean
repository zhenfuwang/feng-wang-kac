import FengWangKac.SharpTailScore
import FengWangKac.SharpTailScoreWeight
import FengWangKac.SharpTailCutoff

/-!
# Relative score of the localized power tilt

The support of the smooth cutoff lies inside the sublevel used for
truncation. Only the smooth multiplier needs differentiation. The
remaining derivative of the cutoff is a radial shift, hence invisible
to the collision form.
-/

noncomputable section
open MeasureTheory Real Finset
open scoped ContDiff

namespace FengWangKac.Sharp

variable {N : ℕ} {P : Configuration N → ℝ} {l L K B p : ℝ} {A : Configuration N → Configuration N}
  {f : Velocity → ℝ}

def cutoffScore (f : Velocity → ℝ) (A : Configuration N → Configuration N) (K p : ℝ) :=
  localizedScore (tiltWeight K N ∘ energy) (p • shiftScore f A)

theorem tiltWeight_nonneg (K : ℝ) (N : ℕ) (x : ℝ) : 0 ≤ tiltWeight K N x := sq_nonneg _

theorem tiltWeight_compact (hK : 0 < K) (hn : 0 < N) :
    HasCompactSupport (tiltWeight K N ∘ energy (N := N)) := by
  apply HasCompactSupport.of_support_subset_isCompact (lowEnergy_isCompact (2*K) N)
  intro V hv
  by_contra h
  apply hv
  change tiltRoot K V ^ 2 = 0
  rw [tiltRoot_zero hK hn h]
  norm_num

theorem tensor_power_gradient (hf : ContDiff ℝ 1 f) (hp : ∀ v, 0 < f v)
    (V : Configuration N) (i : Fin N) (r : ℝ) :
    particleGradient (fun U => tensorDensity f U ^ r) i V =
      tensorDensity f V ^ r • (r • productScore f) V i := by
  have ht : ContDiff ℝ 1 (tensorDensity (N := N) f) :=
    contDiff_prod (t := univ) (f := fun (j : Fin N) (W : Configuration N) => f (W j))
      fun j _ => hf.comp (contDiff_apply ℝ Velocity j)
  have hv := tensorDensity_pos hp V
  rw [particleGradient_rpow (ht.differentiable le_rfl V) hv.ne',
    particleGradient_tensorDensity (hf.differentiable le_rfl) hp,
    smul_smul,mul_assoc,rpow_sub_one_mul hv]
  simp only [Pi.smul_apply,productScore,mul_smul,smul_comm (r : ℝ)]

theorem cutoff_score_eq (f : Velocity → ℝ) (A : Configuration N → Configuration N)
    (K p : ℝ) :
    shiftScore f (localizedScore (tiltWeight K N ∘ energy) (p • A) +
      (1-p) • productScore f) = cutoffScore f A K p := by
  funext V i
  simp only [shiftScore,cutoffScore,localizedScore,Pi.sub_apply,Pi.add_apply,Pi.smul_apply]
  module

private theorem tiltPower_eq (hP : PowerEnvelope l L P)
    (hG : PowerEnvelope l L (tensorDensity (N := N) f)) (K p q : ℝ) :
    (fun V => tensorDensity f V ^ (1 - p) * localizedDensity (tiltWeight K N ∘ energy)
      (fun W => P W ^ p) q V) =ᵐ[volume]
      localizedDensity (tiltWeight K N ∘ energy) (powerDensity P (tensorDensity f) p) q := by
  filter_upwards [hP.pos,hG.pos] with V hv hw
  rw [localizedDensity,localizedDensity,powerDensity,Real.div_rpow hv.le hw.le,
    Real.rpow_sub hw,Real.rpow_one]
  ring

theorem PowerEnvelope.localized_score (hP : PowerEnvelope l L P)
    (hG : PowerEnvelope l L (tensorDensity (N := N) f))
    (hl : 0 < l) (hL : 0 < L) (hp : 1 ≤ p)
    (hK : 0 < K) (hn : 0 < N) (ha : HasWeakScore P A)
    (hc : ContDiff ℝ 1 f) (hf : ∀ v, 0 < f v) (hg : Continuous (logGradient f)) (q : ℝ) :
    HasWeakScore (localizedDensity (tiltWeight K N ∘ energy) (powerDensity P (tensorDensity f) p) q)
      (localizedScore (tiltWeight K N ∘ energy) (p • A) + (1 - p) • productScore f) := by
  let χ := tiltWeight K N ∘ energy (N := N)
  let U := localizedDensity χ (fun V => P V ^ p) q
  have hd := hP.power_score hl hL hp ha
  have hi := hP.rpow_integrable hl hp
  have hχ : ContDiff ℝ ∞ χ := (tiltWeight_smooth K N).comp contDiff_energy
  have hd' := hd.localized hi hχ (tiltWeight_compact hK hn) (fun V => tiltWeight_nonneg K N _) q
  have hU : Integrable U := by
    apply Integrable.div_const
    refine hi.bdd_mul' hχ.continuous.aestronglyMeasurable (c := 1) ?_
    filter_upwards with V
    change ‖tiltRoot K V ^ 2‖ ≤ 1
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (tiltRoot_range K V).2
  have hs : Function.support U ⊆ lowEnergy (2 * K) N := by
    intro V hv
    by_contra h
    apply hv
    change tiltRoot K V ^ 2 * P V ^ p / q = 0
    simp [tiltRoot_zero hK hn h]
  have ht : ContDiff ℝ 1 (tensorDensity (N := N) f) :=
    contDiff_prod (t := univ) (f := fun (j : Fin N) (W : Configuration N) => f (W j))
      fun j _ => hc.comp (contDiff_apply ℝ Velocity j)
  have hw := ht.rpow_const_of_ne (p := 1 - p) (fun V => (tensorDensity_pos hf V).ne')
  have hy (i : Fin N) : Continuous (fun V => ((1 - p) • productScore f) V i) := by
    change Continuous (fun V : Configuration N => (1-p) • logGradient f (V i))
    exact continuous_const.smul (hg.comp (continuous_apply i))
  exact congr_score (weight_score hd' hU hs hw hy (fun V i => tensor_power_gradient hc hf V i _))
    (tiltPower_eq hP hG K p q)

theorem PowerEnvelope.cutoff_score (hP : PowerEnvelope l L P)
    (hG : PowerEnvelope l L (tensorDensity (N := N) f))
    (hl : 0 < l) (hL : 0 < L) (hp : 1 ≤ p)
    (hK : 0 < K) (hn : 0 < N) (hB : 2 * K ≤ B) (ha : HasWeakScore P A)
    (hc : ContDiff ℝ 1 f) (hf : ∀ v, 0 < f v) (hg : Continuous (logGradient f))
    (hz : 0 < truncatedPower P (tensorDensity f) B p)
    (hm : 0 < tiltMass P (tensorDensity f) K B p) :
    HasWeakRelativeScore (cutoffTilt P (tensorDensity f) K B p) f (cutoffScore f A K p) := by
  have hs := cutoffTilt_support P (tensorDensity f) hK hn B p
  have hi := (hP.cutoffTilt_entropyPair hG hl hL hz hm).integrable_left
  rw [← cutoff_score_eq]
  refine HasWeakScore.relative ?_ hi hs hg
  rw [cutoffTilt_eq_localized _ _ hK hn hB p]
  exact hP.localized_score hG hl hL hp hK hn ha hc hf hg _

theorem cutoffScore_collision (f : Velocity → ℝ) (A : Configuration N → Configuration N)
    (K p : ℝ) (V : Configuration N) :
    collisionForm V (cutoffScore f A K p V) = collisionForm V (p • shiftScore f A V) := by
  let ψ := tiltWeight K N
  have hψ : Differentiable ℝ ψ := (tiltWeight_smooth K N).differentiable (by simp)
  have he : cutoffScore f A K p V = fun i => (p • shiftScore f A V) i +
      ((ψ (energy V))⁻¹ * (2 * deriv ψ (energy V))) • V i := by
    funext i
    change (p • shiftScore f A V) i +
      (ψ (energy V))⁻¹ • particleGradient (ψ ∘ energy) i V = _
    rw [particleGradient_comp_energy hψ,smul_smul]
  rw [he,collisionForm_radial_shift]

end FengWangKac.Sharp
