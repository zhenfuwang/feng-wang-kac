import FengWangKac.BoltzmannHSEwDomain

/-! # Weighted supporting functional for Fisher information -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Fisher.Weighted
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport

variable {c C a A L B K M R T r s t d δ ε τ γ l D ν₀ Λ α : ℝ}
variable {c' C' a' A' L' : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n k j : ℕ} {p : Pair} {σ : Direction}

/-- The first variation has a transport term from differentiating
the weight in the velocity integration by parts. -/
def transport (f : Velocity → ℝ) (v : Velocity) :=
  fderiv ℝ weight v ((2:ℝ) • logGradient f v)

def test (f : Velocity → ℝ) (v : Velocity) := weight v * potential f v - transport f v

def scale (L : ℝ) := (L^2 + 6*L) + 4*(2*L+L^2)

theorem principal_bound (hf : Datum f C a L) :
    SixthTest (fun v => weight v * potential f v) (L^2 + 6*L) := by
  have ht := potential_test hf
  refine ⟨weight_continuous.measurable.mul ht.measurable,ht.nonneg,fun v => ?_⟩
  rw [norm_mul,Real.norm_of_nonneg (weight_pos v).le]
  exact (mul_le_mul_of_nonneg_left (ht.bound v) (weight_pos v).le).trans_eq
    (by unfold sixth; ring)

theorem transport_bound (hf : Datum f C a L) : SixthTest (transport f) (4*(2*L+L^2)) :=
  weight_eval_bound (information_test hf).vector (information_test hf).nonneg
    (information_test hf).first

theorem test_bound (hf : Datum f C a L) : SixthTest (test f) (scale L) := by
  have hp := principal_bound hf
  have ht := transport_bound hf
  refine ⟨hp.measurable.sub ht.measurable,add_nonneg hp.nonneg ht.nonneg,fun v => ?_⟩
  exact (norm_sub_le _ _).trans ((add_le_add (hp.bound v) (ht.bound v)).trans_eq
    (add_mul _ _ _).symm)

theorem test_integral (hf : Datum f C a L) (hg : Strong g) :
    (∫ v, test f v * g v) = ∫ v, weight v * linearization f g v := by
  have hi := hg.scalar (principal_bound hf)
  have hj := hg.scalar (transport_bound hf)
  have hk : Integrable (fun v => weight v * linearization f g v) := hg.tested (information_test hf)
  have he := potential_integral hf hg.domain
  have h₁ (v : Velocity) : weight v * potential f v * g v =
      potential f v * (weight * g) v := by rw [Pi.mul_apply]; ring
  have h₂ (v : Velocity) : linearization f (weight * g) v =
      weight v * linearization f g v + transport f v * g v := multiplier hg.diff v
  simp_rw [h₂] at he
  rw [integral_add hk hj] at he
  unfold test
  simp_rw [sub_mul]
  rw [integral_sub hi hj]
  simp_rw [h₁,he,add_sub_cancel_right]

theorem test_cutoff (hf : Datum f C a L) (hb : b.Folded) (hc : b.Cutoff)
    (hγ : VerySoft γ) :
    (∫ v, test f v * Q (full b γ) f f v) =
      ∫ x, weight (before x).1 * variation γ f x ∂(full b γ).law := by
  rw [test_integral hf (operator_strong hf hb hc hγ),variation_eq]
  exact (weighted_action (information_test hf) hf hb hc hγ).2

theorem weighted_energy_bound (hf : LogSlice f c C a A L) (v : Velocity) :
    ‖weight v * energyDensity (amplitude f) v‖ ≤
      L^2/4 * (sixth v * bell C a v) := by
  have hp := hf.density.pos v
  have hw := weight_pos v
  rw [amplitude_energy hf,Real.norm_of_nonneg (by positivity)]
  have h := mul_le_mul (hf.bounds.upper v) (score_square hf.logControl v)
    (sq_nonneg _) (hp.le.trans (hf.bounds.upper v))
  rw [score_norm] at h
  unfold sixth
  linarith only [mul_le_mul_of_nonneg_left h hw.le]

theorem weighted_energy_int (hf : LogSlice f c C a A L) :
    Integrable (fun v => weight v * energyDensity (amplitude f) v) :=
  ((sixth_bell hf.bounds.decay C).const_mul (L^2/4)).mono'
    (weight_continuous.aestronglyMeasurable.mul (amplitude_energy_int hf).aestronglyMeasurable)
    (ae_of_all _ (weighted_energy_bound hf))

theorem support (hf : Datum f C a L) (hg : Datum g C' a' L') :
    (∫ v, test f v * g v) ≤ info g := by
  rw [test_integral hf (density_strong hg),info,← integral_const_mul]
  refine integral_mono ((density_strong hg).tested (information_test hf))
    ((weighted_energy_int hg.slice).const_mul _) (fun v => ?_)
  change weight v * linearization f g v ≤ 4 * (weight v * energyDensity (amplitude g) v)
  rw [mul_left_comm (4:ℝ)]
  refine mul_le_mul_of_nonneg_left (sub_nonneg.mp ?_) (weight_pos _).le
  rw [pointwise_gap f hg]
  exact mul_nonneg (hg.density.pos _).le (sq_nonneg _)

theorem contact (hf : Datum f C a L) : (∫ v, test f v * f v) = info f := by
  rw [test_integral hf (density_strong hf),info,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  dsimp only
  rw [mul_left_comm (4:ℝ)]
  refine congrArg (weight v * ·) (Eq.symm (sub_eq_zero.mp ?_))
  rw [pointwise_gap f hf,sub_self,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero]

end FengWangKac.Boltzmann.Fisher.Weighted
