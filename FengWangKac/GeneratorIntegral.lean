import FengWangKac.CoulombDivergence

/-!
# Vanishing integral of the Kac generator

For a smooth compactly supported test the two particle divergences of each
pair flux are absolutely integrable and have zero integral separately.
The second particle is treated by the evenness of the Coulomb coefficient.
Summing over unordered pairs gives the weak stationarity identity for volume.
-/

noncomputable section

open MeasureTheory Finset
open scoped ContDiff InnerProductSpace

namespace FengWangKac

variable {N : ℕ}

theorem coulomb_even (z p : Velocity) : coulomb (-z) p = coulomb z p := by
  simp only [coulomb, norm_neg, inner_neg_left, neg_div, neg_smul, smul_neg, neg_neg]

/-- The integrated pair term is zero before summation over the particle labels. -/
theorem kacPairFlux_divergences {φ : Configuration N → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hk : HasCompactSupport φ) {i j : Fin N} (hij : i ≠ j) :
    Integrable (fun V => particleDivergence (kacPairFlux φ i j) i V -
      particleDivergence (kacPairFlux φ i j) j V) ∧
    (∫ V, particleDivergence (kacPairFlux φ i j) i V -
      particleDivergence (kacPairFlux φ i j) j V) = 0 := by
  let P := particleGradient φ i - particleGradient φ j
  have hP : ContDiff ℝ ∞ P :=
    (contDiff_particleGradient hφ i).sub (contDiff_particleGradient hφ j)
  have hd := hφ.differentiable (by simp)
  have hK : HasCompactSupport P :=
    (compact_particleGradient hd hk i).sub (compact_particleGradient hd hk j)
  have he : (fun V => coulomb (V j - V i) (P V)) = kacPairFlux φ i j := by
    funext V
    rw [← neg_sub, coulomb_even]
    rfl
  have hi : Integrable (particleDivergence (kacPairFlux φ i j) i) ∧
      (∫ V, particleDivergence (kacPairFlux φ i j) i V) = 0 :=
    coulomb_divergence hij hP hK
  have hj := coulomb_divergence hij.symm hP hK
  rw [he] at hj
  exact ⟨hi.1.sub' hj.1, by rw [integral_sub hi.1 hj.1, hi.2, hj.2, sub_self]⟩

private theorem sum_integrable_zero {ι : Type*} (s : Finset ι)
    {g : ι → Configuration N → ℝ}
    (h : ∀ i ∈ s, Integrable (g i) ∧ (∫ V, g i V) = 0) :
    Integrable (fun V => ∑ i ∈ s, g i V) ∧ (∫ V, ∑ i ∈ s, g i V) = 0 := by
  have hi := fun i hi => (h i hi).1
  exact ⟨integrable_finset_sum s hi, (integral_finset_sum s hi).trans
    (sum_eq_zero fun i hi => (h i hi).2)⟩

/-- The normalized master generator has zero integral on all smooth,
compactly supported tests. This includes particle counts with no pairs. -/
theorem kacGenerator_integral (φ : Configuration N → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hk : HasCompactSupport φ) :
    Integrable (kacGenerator φ) ∧ (∫ V, kacGenerator φ V) = 0 := by
  let g := fun (i j : Fin N) (V : Configuration N) =>
    particleDivergence (kacPairFlux φ i j) i V - particleDivergence (kacPairFlux φ i j) j V
  have h := sum_integrable_zero univ (g := fun i V => ∑ j ∈ Ioi i, g i j V)
    fun i _ => sum_integrable_zero (Ioi i) (g := g i)
      fun j hj => kacPairFlux_divergences hφ hk (mem_Ioi.mp hj).ne
  refine ⟨h.1.div_const (N : ℝ), ?_⟩
  unfold kacGenerator
  rw [integral_div]
  exact (congrArg (fun x : ℝ => x / (N : ℝ)) h.2).trans (zero_div _)

end FengWangKac
