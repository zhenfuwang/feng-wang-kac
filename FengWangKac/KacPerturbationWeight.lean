import FengWangKac.KacPerturbation
import FengWangKac.KacEnvelope

/-!
# Energy localization of a perturbation

On each fixed energy sublevel use the product Maxwellian as a
multiplier, rescaled by a bound on the two densities on a slightly
larger sublevel. The multiplier vanishes outside that larger set.
-/

noncomputable section
open MeasureTheory Real
open scoped ContDiff

namespace FengWangKac

variable {N : ℕ} {F G : ℝ → Configuration N → ℝ}

/-- A bound uniform in time on each fixed energy sublevel. -/
def EnergyLocallyBounded (F : ℝ → Configuration N → ℝ) : Prop :=
  ∀ R : ℝ, ∃ K > (0 : ℝ), ∀ t, 0 ≤ t → ∀ᵐ V ∂volume, energy V ≤ R → F t V ≤ K

theorem KacEnvelope.energy_bounded (h : KacEnvelope F) : EnergyLocallyBounded F := by
  obtain ⟨C,hC,hb⟩ := h.bounded
  intro R
  refine ⟨C,hC,fun t ht => ?_⟩
  filter_upwards [hb t ht] with V hV
  exact fun _ => hV

namespace KacPerturbation

def weight (N : ℕ) (R K r : ℝ) :=
  smoothTransition (R + 1 - r) * maxwellianRadial N r / (2*K)

theorem weight_smooth (N : ℕ) (R K : ℝ) : ContDiff ℝ ∞ (weight N R K) :=
  ((smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)).mul
    (maxwellianRadial_smooth N)).div_const _

theorem weight_pos {K R : ℝ} (hK : 0 < K) (V : Configuration N) (hv : energy V ≤ R) :
    0 < weight N R K (energy V) := by
  rw [weight,smoothTransition.one_of_one_le (by linarith),one_mul,← tensorDensity_maxwellian]
  exact div_pos (tensorDensity_pos maxwellian_pos _) (by positivity)

theorem weight_bound {K R : ℝ} (hK : 0 < K) (V : Configuration N) {x : ℝ}
    (hx : 0 ≤ x) (hb : energy V ≤ R + 1 → x ≤ K) :
    0 ≤ weight N R K (energy V) * x ∧
      weight N R K (energy V) * x ≤ tensorDensity maxwellian V / 2 := by
  have hp := tensorDensity_pos maxwellian_pos V
  rw [weight,← tensorDensity_maxwellian]
  have hs := smoothTransition.nonneg (R + 1 - energy V)
  refine ⟨by positivity,?_⟩
  rcases le_total (energy V) (R+1) with hv | hv
  · refine (mul_le_mul (div_le_div_of_nonneg_right
      (mul_le_of_le_one_left hp.le (smoothTransition.le_one _)) (by positivity))
      (hb hv) hx (by positivity)).trans_eq ?_
    field_simp
  · rw [smoothTransition.zero_of_nonpos (sub_nonpos.mpr hv),zero_mul,zero_div,zero_mul]
    positivity

theorem weighted_integrable {K R : ℝ} (hK : 0 < K) (hf : IsWeakKacSolution F) :
    Integrable (fun V => weight N R K (energy V) * F 0 V) := by
  have hp := maxwellianScale_pos
  refine (hf.integrable (le_refl 0)).bdd_mul
    ((weight_smooth N R K).comp contDiff_energy).continuous.aestronglyMeasurable
    ⟨maxwellianScale⁻¹ ^ N / (2*K),?_⟩
  intro V
  have hs := smoothTransition.nonneg (R + 1 - energy V)
  rw [weight,maxwellianRadial,Real.norm_of_nonneg (by positivity)]
  refine div_le_div_of_nonneg_right ((mul_le_of_le_one_left (by positivity)
    (smoothTransition.le_one _)).trans ?_) (by positivity)
  exact mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sub_nonneg.mpr (energy_ge_count V))))

theorem perturb_envelope {K R : ℝ} (hK : 0 < K)
    (hf : IsWeakKacSolution F) (hg : IsWeakKacSolution G)
    (hF : ∀ t, 0 ≤ t → ∀ᵐ V ∂volume, energy V ≤ R+1 → F t V ≤ K)
    (hG : ∀ t, 0 ≤ t → ∀ᵐ V ∂volume, energy V ≤ R+1 → G t V ≤ K) :
    KacEnvelope (perturb (weight N R K) F G) := by
  let A := maxwellianScale⁻¹ ^ N * exp ((N:ℝ)/2)
  have hA : 0 < A := by have := maxwellianScale_pos; unfold A; positivity
  refine ⟨2*A,by positivity,1/2,by norm_num,1/2,by norm_num,A/2,by positivity,?_⟩
  intro t ht
  filter_upwards [hf.nonneg t ht,hg.nonneg t ht,hF t ht,hG t ht] with V hf' hg' h₁ h₂
  obtain ⟨a,b⟩ := weight_bound hK V hf' h₁
  obtain ⟨c,d⟩ := weight_bound hK V hg' h₂
  have he : tensorDensity maxwellian V = A * exp (-(1/2) * energy V) := by
    rw [tensorDensity_maxwellian,maxwellianRadial,show -(1 / 2 : ℝ) * (energy V - N) =
      (N:ℝ)/2 + -(1/2)*energy V by ring,exp_add,← mul_assoc]
  have hp := tensorDensity_pos maxwellian_pos V
  unfold perturb
  constructor <;> linarith only [a,b,c,d,he,hp]

end KacPerturbation
end FengWangKac
