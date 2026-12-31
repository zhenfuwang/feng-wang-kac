import FengWangKac.BoltzmannSuperlevelFlux

/-! # Testing the time derivative with a frozen density superlevel set -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace Superlevel
open Appendix.Regularized Fisher.LocalCap Comparison
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {Z H : ℝ → ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y h j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}

def applyGate (M : ℝ) (f g : Velocity → ℝ) := ∫ v, gate M f v * g v

theorem apply_int (M : ℝ) (hf : Measurable f) (hg : Integrable g) :
    Integrable (fun v => gate M f v * g v) :=
  hg.bdd_mul (gate_meas hf M).aestronglyMeasurable ⟨1,gate_bound M f⟩

def functional (M : ℝ) (hf : Measurable f) : Space →ₗ[ℝ] ℝ where
  toFun X := applyGate M f X
  map_add' X Y := by
    unfold applyGate
    rw [← integral_add (apply_int M hf (L1.integrable_coeFn X))
      (apply_int M hf (L1.integrable_coeFn Y))]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add X Y] with v hv
    rw [hv,Pi.add_apply,mul_add]
  map_smul' c X := by
    unfold applyGate
    rw [RingHom.id_apply,smul_eq_mul,← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul c X] with v hv
    rw [hv,Pi.smul_apply,smul_eq_mul,mul_left_comm]

def dual (M : ℝ) (hf : Measurable f) : Space →L[ℝ] ℝ :=
  (functional M hf).mkContinuous 1 fun X => by
    change ‖∫ v, gate M f v * X v‖ ≤ 1 * ‖X‖
    rw [one_mul,L1.norm_eq_integral_norm]
    refine (norm_integral_le_integral_norm _).trans (integral_mono
      (apply_int M hf (L1.integrable_coeFn X)).norm (L1.integrable_coeFn X).norm ?_)
    intro v
    simp only [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (gate_bound _ _ _)

theorem dual_eq (M : ℝ) (hf : Measurable f) (hg : Integrable g) :
    dual M hf (embed g) = applyGate M f g := by
  change applyGate M f (embed g) = applyGate M f g
  unfold applyGate
  refine integral_congr_ae ?_
  filter_upwards [ae_embed hg] with v hv
  rw [hv]

theorem derivative (hl : S.Limit φ u) (ht : 0 ≤ t) (M : ℝ) (hf : Measurable g) :
    HasDerivWithinAt (fun τ => applyGate M g (u τ))
      (applyGate M g (flux b γ (u t))) (Ici 0) t := by
  have he := ((dual M hf).hasFDerivAt (x := embed (u t))).comp_hasDerivWithinAt t
    (StrongLimit.derivative hl ht)
  rw [dual_eq M hf (flux_integrable (hl.difference_integrable ht))] at he
  exact he.congr (fun s hs => (dual_eq M hf (hl.density s hs).integrable).symm)
    (dual_eq M hf (hl.density t ht).integrable).symm

theorem linear_upper (hf : Density f) (hg : Density g) (hM : 0 < M) (hL : 0 < L) :
    applyGate M f g ≤ L * size M f + tail L g := by
  unfold size tail applyGate
  rw [← integral_const_mul,← integral_add ((gate_int hf hM).const_mul L) (excess_int hg hL.le)]
  refine integral_mono (apply_int M hf.measurable hg.integrable)
    (((gate_int hf hM).const_mul L).add (excess_int hg hL.le)) ?_
  intro v
  dsimp only
  unfold gate excess
  split
  · rw [one_mul,mul_one]
    linarith only [le_max_left (g v - L) 0]
  rw [zero_mul,mul_zero,zero_add]
  exact le_max_right _ _

theorem linear_exact (hf : Density f) (hM : 0 < M) :
    applyGate M f f = M * size M f + tail M f := by
  unfold size tail applyGate
  rw [← integral_const_mul,← integral_add ((gate_int hf hM).const_mul M) (excess_int hf hM.le)]
  exact integral_congr_ae (ae_of_all _ fun v => by dsimp only; rw [← exact_split]; ring)

end Superlevel
end FengWangKac.Boltzmann.Continuation.Viscosity
