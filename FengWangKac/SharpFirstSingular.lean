import FengWangKac.ShortTailMarginalMoment
import FengWangKac.SharpTailBasic

/-!
# Inverse-square separation for Gaussian particle envelopes

The bound is for passage to the limit with the particle count fixed.
Rescaling a Gaussian envelope allows reuse of the singular moment
estimate for exponentially dominated densities.
-/

noncomputable section
open MeasureTheory Real Finset
namespace FengWangKac.Sharp.First
open ShortTail

variable {n : ℕ} {l L : ℝ} {P : Configuration n → ℝ}

def normalizer (b : ℝ) := (b * exp (2*energyTilt b) / gaussianMomentBound b) * exp (2*energyTilt b)

theorem normalizer_pos {b : ℝ} (hb : 0 < b) : 0 < normalizer b :=
  mul_pos (div_pos (mul_pos hb (exp_pos _)) (moment_pos hb)) (exp_pos _)

theorem tensor_ref (V : Configuration n) (b : ℝ) :
    tensorDensity (reference b) V = (normalizer b)^n * exp (-(2*energyTilt b)*energy V) := by
  have he (x : Velocity) : reference b x =
      normalizer b * exp (-(2*energyTilt b)*bracket x^2) := by
    rw [normalizer,reference,mul_assoc _ (exp _),← exp_add,bracket_sq]
    ring_nf
  simp only [tensorDensity,he,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,
    energy,mul_sum,exp_sum]

def scale (l L : ℝ) (n : ℕ) :=
  exp (-2 * (n:ℝ)) * normalizer (1/l)^n / exp (L*n)

theorem scale_pos (hl : 0 < l) (L : ℝ) (n : ℕ) : 0 < scale l L n := by
  have := normalizer_pos (one_div_pos.mpr hl)
  unfold scale
  positivity

theorem scaled (hl : 0 < l) (h : PowerEnvelope l L P) :
    Dominated (1/l) (fun V => scale l L n * P V) := by
  have hc := scale_pos hl L n
  let b := 1/l
  have ht : 4 * energyTilt b = l := by unfold b energyTilt; field_simp
  filter_upwards [h.bounds] with V hv
  have he : 0 ≤ energy V := (Nat.cast_nonneg n).trans (energy_ge_count V)
  have ht' := tilt_pos (show 0 < b by unfold b; positivity)
  refine ⟨mul_nonneg hc.le ((exp_pos _).le.trans hv.1),?_⟩
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv.2 hc.le)
    (exp_pos _).le).trans ?_
  rw [scale,tensor_ref,exp_sub]
  let B := exp (-2 * (n:ℝ)) * normalizer b^n
  have hB : 0 ≤ B := mul_nonneg (exp_pos _).le
    (pow_nonneg (normalizer_pos (show 0 < b by unfold b; positivity)).le _)
  calc
    _ = B * exp (energyTilt b * energy V - l * energy V) := by
      unfold B b
      rw [exp_sub]
      field_simp
    _ ≤ B * exp (-(2 * energyTilt b)*energy V) := by
      apply mul_le_mul_of_nonneg_left _ hB
      rw [exp_le_exp]
      nlinarith only [congrArg (fun x => x * energy V) ht,mul_nonneg ht'.le he]
    _ = _ := mul_assoc _ _ _

theorem singular_bound (hl : 0 < l) (L : ℝ) (n : ℕ) :
    ∃ C > (0 : ℝ), ∀ {P : Configuration n → ℝ}, PowerEnvelope l L P →
      ∀ i j : Fin n, i ≠ j →
        Integrable (fun V => ‖V i - V j‖⁻¹ ^ 2 * P V) ∧
        (∫ V, ‖V i - V j‖⁻¹ ^ 2 * P V) ≤ C := by
  obtain ⟨B,hB,h⟩ := weighted_singular_moment (one_div_pos.mpr hl)
  have hc := scale_pos hl L n
  refine ⟨B * exp (-2 * (n:ℝ)) / scale l L n,by positivity,?_⟩
  intro F hF i j hij
  obtain ⟨hi,he⟩ := h (scaled hl hF) (hF.integrable.const_mul _) i j hij
  let X := fun V : Configuration n => ‖V i - V j‖⁻¹^2 * F V
  have hm : AEStronglyMeasurable X volume :=
    (show Measurable (fun V : Configuration n => ‖V i - V j‖⁻¹^2) by fun_prop).aestronglyMeasurable.mul
      hF.integrable.aestronglyMeasurable
  have hu : ∀ᵐ V ∂volume, ‖X V‖ ≤
      ‖V i - V j‖⁻¹^2 * (exp (energyTilt (1/l)*energy V) * (scale l L n * F V)) /
        scale l L n := by
    filter_upwards [hF.pos] with V hv
    have h₁ : 1 ≤ exp (energyTilt (1/l) * energy V) := one_le_exp (mul_nonneg
      (tilt_pos (one_div_pos.mpr hl)).le ((Nat.cast_nonneg n).trans (energy_ge_count V)))
    unfold X
    rw [Real.norm_of_nonneg (by positivity),le_div_iff₀ hc]
    exact (show _ = ‖V i - V j‖⁻¹^2 * (scale l L n * F V) by ring).trans_le
      (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) h₁) (by positivity))
  have hy := (hi.div_const _).mono' hm hu
  refine ⟨hy,(integral_mono_ae hy (hi.div_const _) (hu.mono fun _ hv =>
    (le_abs_self _).trans hv)).trans ?_⟩
  rw [integral_div]
  exact div_le_div_of_nonneg_right he hc.le

end FengWangKac.Sharp.First
