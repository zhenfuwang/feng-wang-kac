import FengWangKac.KacPairLimit
import FengWangKac.SharpTailScoreLimit

/-!
# Testing the regularized equation against a power of the density

For one fixed time slice let χ absorb the reference factor and any
spatial cutoff. Two multipliers account for differentiating the power
and differentiating the test. Both stay bounded on the support of χ.
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace ContDiff Topology

namespace FengWangKac.Sharp.PowerLocal
open KacPairLimit

variable {N : ℕ} {F χ : Configuration N → ℝ} {A : Configuration N → Configuration N}
  {K L : Set (Configuration N)} {q : ℝ}

def test (χ : Configuration N → ℝ) (q : ℝ) (n : ℕ) (F : Configuration N → ℝ)
    (V : Configuration N) := χ V * particleMollify n F V ^ q

def pair (χ : Configuration N → ℝ) (q : ℝ) (F : Configuration N → ℝ)
    (A : Configuration N → Configuration N) (i j : Fin N) (V : Configuration N) :=
  F V ^ q * (χ V * q * pairCost V (A V) i j +
    ⟪cutoffField χ i j V, coulomb (V i - V j) (A V i - A V j)⟫_ℝ) * F V

def first (χ : Configuration N → ℝ) (q : ℝ) (F : Configuration N → ℝ)
    (V : Configuration N) := χ V * (q * F V ^ (q - 1))

def second (K : Set (Configuration N)) (q : ℝ) (F : Configuration N → ℝ) :=
  K.indicator fun V => F V ^ q

private theorem test_gradient (hχ : ContDiff ℝ ∞ χ) (hk : tsupport χ ⊆ K)
    (ha : HasWeakScore F A) (hi : Integrable F) (n : ℕ) (k : Fin N) (V : Configuration N)
    (hp : 0 < particleMollify n F V) :
    particleGradient (test χ q n F) k V =
      first χ q (particleMollify n F) V • particleMollify n (fun W => F W • A W k) V +
      second K q (particleMollify n F) V • particleGradient χ k V := by
  have hd := (particleMollify_smooth hi.locallyIntegrable n).differentiable (by simp) V
  change particleGradient (χ * (fun W => particleMollify n F W ^ q)) k V = _
  rw [particleGradient_mul (hχ.differentiable (by simp) V)
    (hd.rpow_const (Or.inl hp.ne')),particleGradient_rpow hd hp.ne',
    ha.particleGradient_mollify hi,smul_smul,first]
  by_cases hv : V ∈ K
  · rw [second,indicator_of_mem hv]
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
    ⟪particleGradient (test χ q n F) i V -
      particleGradient (test χ q n F) j V,Y⟫_ℝ =
      first χ q (particleMollify n F) V * ⟪particleMollify n (scoreField F A i j) V,Y⟫_ℝ +
      second K q (particleMollify n F) V * ⟪cutoffField χ i j V,Y⟫_ℝ := by
  rw [test_gradient hχ hk ha hi n i V hp,test_gradient hχ hk ha hi n j V hp,
    add_sub_add_comm,← smul_sub,← smul_sub,inner_add_left,real_inner_smul_left,
    real_inner_smul_left,mollify_score ha,cutoffField]

theorem limit_pair (hk : tsupport χ ⊆ K) (hkl : K ⊆ L)
    (F : Configuration N → ℝ) (A : Configuration N → Configuration N) (i j : Fin N)
    (V : Configuration N) :
    pair χ q F A i j V =
      first χ q F V * ⟪scoreField F A i j V,localPairFlux L F A i j V⟫_ℝ +
      second K q F V * ⟪cutoffField χ i j V,localPairFlux L F A i j V⟫_ℝ := by
  by_cases hv : V ∈ K
  · rw [pair,localPairFlux,indicator_of_mem (hkl hv),second,indicator_of_mem hv,
      first,scoreField,← smul_sub,real_inner_smul_left,pairCost,
      real_inner_smul_right,real_inner_smul_right]
    by_cases hf : F V = 0
    · simp [hf]
    rw [rpow_sub_one hf]
    field_simp
  · have ht : V ∉ tsupport χ := fun hx => hv (hk hx)
    simp [pair,first,cutoffField,image_eq_zero_of_notMem_tsupport ht,
      particleGradient_zero_outside ht]

end FengWangKac.Sharp.PowerLocal
