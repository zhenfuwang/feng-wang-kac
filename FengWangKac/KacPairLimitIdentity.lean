import FengWangKac.KacLocalCost
import FengWangKac.KacPairLimitSquare
import FengWangKac.KacPairLimitMultiplier

/-!
# Splitting the tested pair production into two products

Differentiating the logarithm produces a reciprocal multiplier and
the mollified density gradient. Differentiating the cutoff produces
a logarithmic multiplier with a fixed compactly supported field.
At the limit the reciprocal cancels a density factor in the first
product, giving the pair dissipation.
-/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff InnerProductSpace

namespace FengWangKac.KacPairLimit

variable {N : ℕ} {F χ : Configuration N → ℝ} {A : Configuration N → Configuration N}
  {K L : Set (Configuration N)}

private theorem gradient_add_one {g : Configuration N → ℝ} {V : Configuration N}
    (hg : DifferentiableAt ℝ g V) (k : Fin N) :
    particleGradient (fun W => g W + 1) k V = particleGradient g k V := by
  rw [particleGradient_eq (hg.add_const 1),particleGradient_eq hg,fderiv_add_const]

private theorem test_gradient (hχ : ContDiff ℝ ∞ χ) (hk : tsupport χ ⊆ K)
    (ha : HasWeakScore F A) (hi : Integrable F) (n : ℕ) (k : Fin N) (V : Configuration N)
    (hp : 0 < particleMollify n F V) :
    particleGradient (localEntropyTest χ n F) k V =
      inverseFactor χ (particleMollify n F) V • particleMollify n (fun W => F W • A W k) V +
      logFactor K (particleMollify n F) V • particleGradient χ k V := by
  let g := fun W => log (particleMollify n F W)
  have hd := (particleMollify_smooth hi.locallyIntegrable n).differentiable (by simp) V
  have hg : DifferentiableAt ℝ g V := (hd.hasFDerivAt.log hp.ne').differentiableAt
  change particleGradient (χ * (fun W => g W + 1)) k V = _
  rw [particleGradient_mul (hχ.differentiable (by simp) V) (hg.add_const 1),
    gradient_add_one hg]
  unfold g
  rw [particleGradient_log hd hp.ne',ha.particleGradient_mollify hi,smul_smul,inverseFactor]
  by_cases hv : V ∈ K
  · rw [logFactor,indicator_of_mem hv]
  · rw [particleGradient_zero_outside (show V ∉ tsupport χ from fun hx => hv (hk hx)),
      smul_zero,smul_zero]

private theorem mollify_score (ha : HasWeakScore F A) (n : ℕ) (i j : Fin N)
    (V : Configuration N) :
    particleMollify n (scoreField F A i j) V =
      particleMollify n (fun W => F W • A W i) V -
        particleMollify n (fun W => F W • A W j) V := by
  have h (k : Fin N) := particleMollify_integrand (ha.integrable k).locallyIntegrable n V
  unfold particleMollify
  rw [← integral_sub (h i) (h j)]
  simp only [scoreField,smul_sub]

theorem mollified_pair (hχ : ContDiff ℝ ∞ χ) (hk : tsupport χ ⊆ K)
    (ha : HasWeakScore F A) (hi : Integrable F) (n : ℕ) (i j : Fin N)
    (V : Configuration N) (hp : 0 < particleMollify n F V) (Y : Velocity) :
    ⟪particleGradient (localEntropyTest χ n F) i V -
      particleGradient (localEntropyTest χ n F) j V,Y⟫_ℝ =
      inverseFactor χ (particleMollify n F) V * ⟪particleMollify n (scoreField F A i j) V,Y⟫_ℝ +
      logFactor K (particleMollify n F) V * ⟪cutoffField χ i j V,Y⟫_ℝ := by
  rw [test_gradient hχ hk ha hi n i V hp,test_gradient hχ hk ha hi n j V hp,
    add_sub_add_comm,← smul_sub,← smul_sub,inner_add_left,real_inner_smul_left,
    real_inner_smul_left,mollify_score ha,cutoffField]

theorem limit_pair (hk : tsupport χ ⊆ K) (hkl : K ⊆ L)
    (F : Configuration N → ℝ) (A : Configuration N → Configuration N) (i j : Fin N)
    (V : Configuration N) :
    localEntropyPair χ F A i j V =
      inverseFactor χ F V * ⟪scoreField F A i j V,localPairFlux L F A i j V⟫_ℝ +
      logFactor K F V * ⟪cutoffField χ i j V,localPairFlux L F A i j V⟫_ℝ := by
  by_cases hv : V ∈ K
  · rw [localEntropyPair,localPairFlux,indicator_of_mem (hkl hv),logFactor,indicator_of_mem hv,
      cutoffField,inverseFactor,scoreField,← smul_sub,real_inner_smul_left,pairCost]
    congr 1
    rw [real_inner_smul_right]
    by_cases hf : F V = 0
    · simp [hf]
    · field_simp
  · have ht : V ∉ tsupport χ := fun hx => hv (hk hx)
    simp [localEntropyPair,inverseFactor,cutoffField,image_eq_zero_of_notMem_tsupport ht,
      particleGradient_zero_outside ht]

end FengWangKac.KacPairLimit
