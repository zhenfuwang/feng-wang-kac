import FengWangKac.KacNoiseSpace

/-! # Linearity of the noise gradients and their squared norm -/

noncomputable section
open MeasureTheory Filter Real Set
open scoped ContDiff Topology ENNReal

namespace FengWangKac.KacProcess
open ParticleFisher

variable {N : ℕ} {a : InitialBounds} {W R : RadialWeight N}
variable {f g φ : Configuration N → ℝ} {F G : ℝ → Configuration N → ℝ}
variable {μ ν : Measure (Configuration N)} {t s r c B : ℝ} {A D : Set (Configuration N)}
variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {X Y : ℝ → Ω → Configuration N}
variable {hn : 0 < N} {H : Ω → ℝ} {U : Set Ω}
open KacDiffusion Finset Metric Sharp.Difference
variable {z : Velocity} {V : Configuration N} {δ C K D : ℝ}
  {i j : Fin N} {k : Fin 3} {S : Set (Configuration N)}

theorem noiseGradient_linear (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (c : ℝ) (V : Configuration N) :
    noiseGradient (f + c • g) V = noiseGradient f V + c • noiseGradient g V := by
  have hd := (hf.differentiable (by simp) V).hasFDerivAt
  have he := (hg.differentiable (by simp) V).hasFDerivAt
  have hx := (hd.add (he.const_smul c)).fderiv
  ext ⟨i,j,k⟩
  change noiseGradient (f + c • g) V (i,j,k) =
    noiseGradient f V (i,j,k) + c * noiseGradient g V (i,j,k)
  simp only [noiseGradient_apply,hx,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,smul_eq_mul]
  split <;> simp

theorem noiseGradient_sq (φ : Configuration N → ℝ) (V : Configuration N) :
    ‖noiseGradient φ V‖ ^ 2 = covariation φ φ V := by
  rw [EuclideanSpace.norm_sq_eq,covariation,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : Finset.Ioi i = Finset.univ.filter (fun j => i < j) := by ext; simp
  rw [he,Finset.sum_filter,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i < j <;> simp [noiseGradient_apply,hij,sq]

end FengWangKac.KacProcess
