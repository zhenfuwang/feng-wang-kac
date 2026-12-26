import FengWangKac.SharpGeometryFixed
import FengWangKac.SharpGeometryAnnulus

/-!
# Uniform inverse moments of the least affine eigenvalue

The fixed-direction estimate and Fubini give a finite integral over the
annulus for almost every configuration. The deterministic ball estimate
recovers the desired moment and rules out degeneracy on a set of positive
probability.
-/

noncomputable section
open MeasureTheory Real
namespace FengWangKac.Sharp
open Geometry Rosenthal

variable {N : ℕ} {l L b : ℝ}

/-- Explicit cost for any sample size at least 8(b+4). -/
def ellCost (l L b : ℝ) :=
  1 + (coefficient b)⁻¹ * (directions.real Set.univ * exp (8*(b+4)*singleCost l L))

theorem ellCost_pos (l L b : ℝ) : 0 < ellCost l L b := by
  unfold ellCost
  have := coefficient_pos b
  positivity

theorem ell_moment (hl : 0 < l) (hL : 0 < L) (hb : 0 < b)
    (hN : 8*(b+4) ≤ N) {f : Velocity → ℝ} (hf : GaussianProfile l L f) :
    let μ := (hf.toPositiveDensity.law : Measure Velocity)
    (∀ᵐ V ∂law μ N, 0 < ell V) ∧ Integrable (fun V => ell V ^ (-b)) (law μ N) ∧
      (∫ V, ell V ^ (-b) ∂law μ N) ≤ ellCost l L b := by
  intro μ
  haveI : IsProbabilityMeasure μ := inferInstanceAs
    (IsProbabilityMeasure (hf.toPositiveDensity.law : Measure Velocity))
  let Z := fun z : Configuration N × AffineMode => empirical z.1 z.2 ^ (-(b+4))
  let C := exp (8*(b+4)*singleCost l L)
  have hz (V : Configuration N) (q : AffineMode) : 0 ≤ Z (V,q) :=
    rpow_nonneg (empirical_nonneg V q) _
  have h₀ : ∀ᵐ q ∂directions, 1/2 ≤ ‖q‖ :=
    (ae_restrict_mem (μ := modes) measurable_annulus).mono fun q h => h.1
  have h₁ : ∀ᵐ q ∂directions, (∀ᵐ V ∂law μ N, 0 < empirical V q) ∧
      Integrable (fun V => Z (V,q)) (law μ N) ∧ (∫ V, Z (V,q) ∂law μ N) ≤ C :=
    h₀.mono fun q h => fixed_estimate hl hL hf (by positivity) hN h
  have h₂ : ∀ᵐ V ∂law μ N, ∀ᵐ q ∂directions, 0 < empirical V q := by
    rw [Measure.ae_ae_comm (p := fun V : Configuration N => fun q => 0 < empirical V q)
      (measurableSet_lt measurable_const empirical_continuous.measurable)]
    exact h₁.mono fun q h => h.1
  have hm : AEStronglyMeasurable Z ((law μ N).prod directions) :=
    (empirical_continuous.measurable.pow_const _).aestronglyMeasurable
  have hi : Integrable Z ((law μ N).prod directions) := by
    refine (integrable_prod_iff' hm).mpr ⟨h₁.mono fun q h => h.2.1,?_⟩
    refine (integrable_const C).mono' hm.norm.prod_swap.integral_prod_right' ?_
    filter_upwards [h₁] with q hq
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simpa only [Real.norm_of_nonneg (hz _ _)] using hq.2.2
  let Y := fun V => 1 + (coefficient b)⁻¹ * ∫ q, Z (V,q) ∂directions
  have hY : Integrable Y (law μ N) :=
    (integrable_const _).add (hi.integral_prod_left.const_mul _)
  have he : ∀ᵐ V ∂law μ N, 0 < ell V ∧ ell V ^ (-b) ≤ Y V := by
    filter_upwards [h₂,hi.prod_right_ae] with V h hp
    exact recover hb V h hp
  have hI : Integrable (fun V => ell V ^ (-b)) (law μ N) := by
    refine hY.mono' (measurable_ell.pow_const _).aestronglyMeasurable ?_
    filter_upwards [he] with V hv
    rw [Real.norm_of_nonneg (rpow_nonneg hv.1.le _)]
    exact hv.2
  refine ⟨he.mono fun V h => h.1,hI,(integral_mono_ae hI hY (he.mono fun V h => h.2)).trans ?_⟩
  unfold Y ellCost
  rw [integral_add (integrable_const _) (hi.integral_prod_left.const_mul _),
    integral_const,show (law μ N).real Set.univ = 1 by simp [measureReal_def],one_smul,
    integral_const_mul,← integral_prod _ hi,integral_prod_symm _ hi]
  refine add_le_add_left (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (coefficient_pos b).le)) _
  exact (integral_mono_ae hi.integral_prod_right (integrable_const C)
    (h₁.mono fun q h => h.2.2)).trans_eq (integral_const C)

theorem ell_inverse (hl : 0 < l) (hL : 0 < L) (hb : 0 < b) :
    ∃ (m₀ : ℕ) (C : ℝ), 0 < C ∧ ∀ m ≥ m₀, ∀ f, ∀ hf : GaussianProfile l L f,
      let μ := (hf.toPositiveDensity.law : Measure Velocity)
      (∀ᵐ V ∂law μ m, 0 < ell V) ∧ Integrable (fun V => ell V ^ (-b)) (law μ m) ∧
        (∫ V, ell V ^ (-b) ∂law μ m) ≤ C := by
  refine ⟨⌈8*(b+4)⌉₊,ellCost l L b,ellCost_pos _ _ _,fun m hm f hf => ?_⟩
  exact ell_moment hl hL hb (Nat.ceil_le.mp hm) hf

end FengWangKac.Sharp
