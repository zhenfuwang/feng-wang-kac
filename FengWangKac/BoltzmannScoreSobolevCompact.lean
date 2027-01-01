import FengWangKac.BoltzmannScorePowerTime

/-! # The three-dimensional Sobolev inequality at nonintegral exponents -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace ScoreSobolev
open Appendix.ClassicalUpgrade hiding sample
open Fisher Fisher.LocalCap Appendix.Regularized Appendix.Regularized.Transport
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x y z ξ ζ h : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i j k : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {X Y H N Z G E Q p q θ c₀ A₀ R₀ L₀ : ℝ}
variable {J J' : Spin} {V W : Frame} {e e' σ : Direction}
variable {F : Spin → ℝ} {ψ : ℝ → ℝ} {P₀ : ℝ → Spin → ℝ}
open LocalMass.Interior.Bootstrap.Flow
open ScorePower
open scoped NNReal

theorem integral_power {E : Type*} [NormedAddCommGroup E] {F : Velocity → E}
    (h : Continuous F) (hp : 0 < p) :
    (∫ v, ‖F v‖^p) = (eLpNorm F (p.toNNReal : ℝ≥0∞) volume).toReal ^ p := by
  have he := eLpNorm_nnreal_pow_eq_lintegral (μ := volume) (f := F)
    (Real.toNNReal_pos.mpr hp).ne'
  rw [Real.coe_toNNReal _ hp.le] at he
  rw [ENNReal.toReal_rpow,he,integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun v => Real.rpow_nonneg (norm_nonneg _) p)
    (h.norm.rpow_const fun _ => Or.inr hp.le).aestronglyMeasurable]
  congr 1
  refine lintegral_congr fun v => ?_
  change ENNReal.ofReal (‖F v‖^p) = ‖F v‖ₑ^p
  rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le,ofReal_norm_eq_enorm]

def constant (p : ℝ) : ℝ :=
  eLpNormLESNormFDerivOfEqInnerConst (volume : Measure Velocity) p.toNNReal

theorem constant_nn (p : ℝ) : 0 ≤ constant p := NNReal.coe_nonneg _

theorem compact (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g)
    (hp : 1 ≤ p) (hq : 0 < q) (he : (p*q)⁻¹ = p⁻¹ - (3:ℝ)⁻¹)
    (hi : (∫ v, ‖fderiv ℝ g v‖^p) ≤ B) :
    Expected volume (fun v => ‖g v‖^(p*q)) ((constant p^p * B)^q) := by
  have hp' := zero_lt_one.trans_le hp
  have ht := mul_pos hp' hq
  have h₀ : (1:ℝ≥0) ≤ p.toNNReal :=
    NNReal.coe_le_coe.mp (by rw [Real.coe_toNNReal _ hp'.le,NNReal.coe_one]; exact hp)
  have hs := eLpNorm_le_eLpNorm_fderiv_of_eq_inner volume hg hc
    (p := p.toNNReal) (p' := (p*q).toNNReal) h₀ (by simp [Velocity]) (by
      simpa [Velocity,finrank_euclideanSpace_fin,Real.coe_toNNReal _ ht.le,
        Real.coe_toNNReal _ hp'.le] using he)
  have hd := hg.continuous_fderiv le_rfl
  have hm := hd.memLp_of_hasCompactSupport (μ := volume) (p := (p.toNNReal : ℝ≥0∞)) (hc.fderiv ℝ)
  have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hm.2.ne) hs
  rw [ENNReal.toReal_mul,ENNReal.coe_toReal] at hh
  have hi' := hg.continuous.memLp_of_hasCompactSupport (μ := volume)
    (p := ((p*q).toNNReal : ℝ≥0∞)) hc
  have hmem := hi'.integrable_norm_rpow (ENNReal.coe_ne_zero.mpr
    (Real.toNNReal_pos.mpr ht).ne') ENNReal.coe_ne_top
  rw [ENNReal.coe_toReal,Real.coe_toNNReal _ ht.le] at hmem
  refine ⟨hmem,?_⟩
  rw [integral_power hg.continuous ht,Real.rpow_mul ENNReal.toReal_nonneg]
  rw [integral_power hd hp'] at hi
  apply Real.rpow_le_rpow (by positivity) _ hq.le
  refine (Real.rpow_le_rpow ENNReal.toReal_nonneg hh hp'.le).trans ?_
  rw [Real.mul_rpow (NNReal.coe_nonneg _) ENNReal.toReal_nonneg]
  exact mul_le_mul_of_nonneg_left hi (Real.rpow_nonneg (constant_nn p) _)

def critical (ν₀ : ℝ) := 3/(1-ν₀)

theorem critical_pos (hu : ν₀ < 1) : 0 < critical ν₀ :=
  div_pos (by norm_num) (sub_pos.mpr hu)

theorem critical_eq (hn : 0 < ν₀) (hu : ν₀ < 1) :
    ((2+ν₀)*critical ν₀)⁻¹ = (2+ν₀)⁻¹ - (3:ℝ)⁻¹ := by
  have := sub_pos.mpr hu
  unfold critical
  field_simp
  ring

end ScoreSobolev
end FengWangKac.Boltzmann.Continuation.Viscosity
