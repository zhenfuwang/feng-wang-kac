import FengWangKac.SharpLowerBlockMean
import FengWangKac.SharpTailFisherCost

/-! # Covariances of centered product measures -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ContDiff Topology InnerProductSpace
namespace FengWangKac.Sharp.Lower

variable {n k : ℕ} {F G X Y : Configuration n → ℝ} {a B C D M : ℝ}
open Rosenthal Ghost
variable {r : ℕ} {p l L : ℝ} {f : Velocity → ℝ}
open DualFlux
variable {A : Velocity →L[ℝ] Velocity}

def sigma (A : Velocity →L[ℝ] Velocity) (f : Velocity → ℝ) := ∫ v, quad A v * f v

theorem finite_energy (hl : 0 < l) (hL : 0 < L) (hn : 0 < n)
    (h : PowerEnvelope l L F) : FiniteEnergy F :=
  ⟨h.integrable,h.pos.mono fun _ hv => hv.le,h.energy_integrable hl hL hn⟩

theorem finite_product (hl : 0 < l) (hL : 0 < L) (hn : 0 < n)
    (hf : GaussianProfile l L f) (hc : Continuous f) :
    FiniteEnergy (tensorDensity (N := n) f) :=
  finite_energy (lt_min hl zero_lt_one) (zero_lt_one.trans (envelopeCost_gt_one l hL))
    hn (product_envelope hl hL hf hc n)

theorem cov_product_diag (hf : PositiveDensity f) (A : Velocity →L[ℝ] Velocity)
    (i : Fin n) : cov A (tensorDensity f) i i = sigma A f := by
  exact (product_test hf
    (measurePreserving_eval (fun _ : Fin n => (hf.law : Measure Velocity)) i)
    (continuous_quad A).measurable).2.trans (hf.integral_law (quad A))

theorem law_first (hl : 0 < l) (hL : 0 < L) (hf : GaussianProfile l L f) :
    Integrable (fun v => v) (hf.toPositiveDensity.law : Measure Velocity) := by
  have hi := (norm_moment hl hL zero_lt_one hf).integ
  refine (hi.add (integrable_const (1:ℝ))).mono' (by fun_prop) ?_
  filter_upwards with v
  simp only [pow_one,Pi.add_apply]
  nlinarith [sq_nonneg (‖v‖ - 1)]

theorem cov_product_off (hl : 0 < l) (hL : 0 < L) (hf : GaussianProfile l L f)
    (hc : Continuous f) (hm : (∫ v, f v • v) = 0)
    (A : Velocity →L[ℝ] Velocity) {i j : Fin n} (hij : i ≠ j) :
    cov A (tensorDensity f) i j = 0 := by
  let μ := (hf.toPositiveDensity.law : Measure Velocity)
  have hg : Measurable (fun z : Velocity × Velocity => ⟪A z.1,z.2⟫_ℝ) := by fun_prop
  obtain ⟨he,hp⟩ := product_test hf.toPositiveDensity (pair_projection μ hij) hg
  have hi := he.mp ((finite_product hl hL (Fin.pos i) hf hc).cov_integrable A i j)
  refine hp.trans ?_
  rw [integral_prod _ hi]
  have hz (v : Velocity) : (∫ w, ⟪A v,w⟫_ℝ ∂μ) = 0 := by
    have he := (innerSL ℝ (A v)).integral_comp_comm (law_first hl hL hf)
    rw [law_mean hf.toPositiveDensity hm,map_zero] at he
    exact he
  simp only [hz,integral_zero]

theorem product_covariances (hl : 0 < l) (hL : 0 < L) (hn : 0 < n)
    (hf : GaussianProfile l L f) (hc : Continuous f) (hm : (∫ v, f v • v) = 0)
    (A : Velocity →L[ℝ] Velocity) :
    Covariances A (tensorDensity (N := n) f) (sigma A f) 0 :=
  ⟨finite_product hl hL hn hf hc,cov_product_diag hf.toPositiveDensity A,
    fun _ _ => cov_product_off hl hL hf hc hm A⟩

end FengWangKac.Sharp.Lower
