import FengWangKac.SharpLowerProduct
import FengWangKac.SharpSmoothTransferData
import FengWangKac.KacMomentumEnergy

/-! # Exact conservation of the sum of all quadratic covariances -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ContDiff Topology InnerProductSpace
namespace FengWangKac.Sharp.Lower

variable {n k : ℕ} {F G X Y : Configuration n → ℝ} {a B C D M : ℝ}
open Rosenthal Ghost
variable {r : ℕ} {p l L : ℝ} {f : Velocity → ℝ}
open DualFlux
variable {A : Velocity →L[ℝ] Velocity}

variable {P : ℝ → Configuration n → ℝ} {t d c : ℝ}

theorem Covariances.full_mean (h : Covariances A F d c) (hn : 0 < n) :
    (∫ V, F V * block A V) = d + ((n:ℝ)-1) * c :=
  h.block_mean (Function.Embedding.refl _) hn

theorem preserves_block (hP : IsWeakKacSolution P) (ht : 0 ≤ t)
    (h₀ : P 0 =ᵐ[volume] F) (hf : FiniteEnergy F) (A : Velocity →L[ℝ] Velocity) :
    (∫ V, P t V * block A V) = ∫ V, F V * block A V := by
  let ψ := fun z : Velocity × ℝ => quad A z.1 / n
  have hc : Continuous ψ := ((continuous_quad A).comp continuous_fst).div_const _
  have he : (fun V => ψ (momentumEnergy V) * P 0 V) =ᵐ[volume] fun V => F V * block A V := by
    filter_upwards [h₀] with V hv
    rw [hv,mul_comm]
    rfl
  have hi : Integrable (fun V => F V * block A V) :=
    hf.block_integrable A (Function.Embedding.refl _)
  refine Eq.trans ?_ ((hP.preservesMomentumEnergyLaw ht ψ hc.measurable
    (hi.congr he.symm)).2.trans (integral_congr_ae he))
  apply integral_congr_ae
  filter_upwards with V
  rw [mul_comm]
  rfl

theorem conserved_covariances (hl : 0 < l) (hL : 0 < L)
    (hf : GaussianProfile l L f) (hc : Continuous f) (hm : (∫ v, f v • v) = 0)
    (hP : IsWeakKacSolution P) (h₀ : P 0 =ᵐ[volume] tensorDensity f) (ht : 0 ≤ t)
    (A : Velocity →L[ℝ] Velocity) {i j : Fin n} (hij : i ≠ j) :
    Covariances A (P t) (cov A (P t) i i) (cov A (P t) i j) ∧
    cov A (P t) i i + ((n:ℝ)-1) * cov A (P t) i j = sigma A f := by
  have hn := Fin.pos i
  have h₁ := product_covariances hl hL hn hf hc hm A
  have h₂ := finite_energy (lt_min hl zero_lt_one) (zero_lt_one.trans (envelopeCost_gt_one _ hL))
    hn (solution_envelope hl hL hf hc hn hP h₀ ht)
  have h := covariances h₂ (product_exchangeability hl hL hn hf hc hP h₀ ht) A hij
  refine ⟨h,?_⟩
  rw [← h.full_mean hn,preserves_block hP ht h₀ h₁.finite,h₁.full_mean hn,mul_zero,add_zero]

end FengWangKac.Sharp.Lower
