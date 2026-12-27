import FengWangKac.BoltzmannPovznerJump

/-! # Averaged entropy loss for a pair with disparate energies -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {x y z w U R L δ γ : ℝ} {p : Pair} {σ : Direction} {b : Angular} {n : ℕ}

def angularDrift (b : Angular) (R : ℝ) (p : Pair) :=
  ∫ σ, b (dot (incoming p) σ) * psiJump R p σ ∂surface

def pairDrift (b : Angular) (γ R : ℝ) (p : Pair) :=
  (full b γ).pair.generator (psiPair R) p

theorem pairDrift_eq (b : Angular) (hγ : 0 < γ) (R : ℝ) (p : Pair) :
    pairDrift b γ R p = speed p ^ γ * angularDrift b R p := by
  rw [pairDrift,Jump.generator,angularDrift,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with σ
  change full b γ (p,σ) * _ = _
  rw [hard_eq b hγ,mul_assoc,Jump.move,Rate.pair_target]
  rfl

theorem drift_integrable (hb : b.Cutoff) (hR : 0 < R) (p : Pair) :
    Integrable (fun σ => b (dot (incoming p) σ) * psiJump R p σ) surface := by
  have hi := hb.integrable (incoming p)
  refine (hi.mul_const (energy p)).mono' (hi.1.mul (measurable_psiJump R p).aestronglyMeasurable) ?_
  filter_upwards with σ
  rw [norm_mul,Real.norm_of_nonneg (b.nonneg _),Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (psiJump_abs hR _ _) (b.nonneg _)

theorem drift_abs (hb : b.Cutoff) (hR : 0 < R) (p : Pair) :
    |angularDrift b R p| ≤ b.mass * energy p := by
  rw [← Real.norm_eq_abs,angularDrift,← b.integral (incoming p),← integral_mul_const]
  apply norm_integral_le_of_norm_le ((hb.integrable _).mul_const _)
  filter_upwards with σ
  rw [norm_mul,Real.norm_of_nonneg (b.nonneg _),Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (psiJump_abs hR _ _) (b.nonneg _)

theorem drift_high (hb : b.Cutoff) (hR : 0 < R) (hu : 2*R^2 ≤ energy p) :
    angularDrift b R p ≤
      6 * √(energy p * ‖p.2‖^2) * b.mass - energy p / 4 * b.betaTwo := by
  have hi := (hb.integrable (incoming p)).const_mul (6*√(energy p * ‖p.2‖^2))
  have hj := (b.second_integrable (incoming p)).const_mul (energy p/4)
  refine (integral_mono (drift_integrable hb hR p) (hi.sub hj) ?_).trans_eq ?_
  · intro σ
    refine (mul_le_mul_of_nonneg_left (psiJump_high hR hu σ) (b.nonneg _)).trans_eq ?_
    simp only [Pi.sub_apply,secondWeight,cosine,dot]
    ring
  rw [integral_sub' hi hj,integral_const_mul,integral_const_mul,b.integral,b.second_integral]

def imbalanceScale (b : Angular) := b.betaTwo / (48 * b.mass)
def imbalanceCut (b : Angular) := (imbalanceScale b)^2

theorem imbalanceScale_bounds (hb : b.Cutoff) : imbalanceScale b ∈ Ioc (0:ℝ) (1/48) :=
  ⟨div_pos b.second_pos (mul_pos (by norm_num) hb.mass_pos),
    (div_le_iff₀ (mul_pos (by norm_num : (0:ℝ) < 48) hb.mass_pos)).mpr
      (by linarith only [hb.mass_bound])⟩

theorem imbalanceCut_bounds (hb : b.Cutoff) : imbalanceCut b ∈ Ioc (0:ℝ) (1/4) := by
  have hh := imbalanceScale_bounds hb
  exact ⟨pow_pos hh.1 _,(pow_le_pow_left₀ hh.1.le hh.2 2).trans (by norm_num)⟩

theorem drift_unbalanced (hb : b.Cutoff) (hR : 0 < R) (hu : 2*R^2 ≤ energy p)
    (hy : ‖p.2‖^2 ≤ imbalanceCut b * ‖p.1‖^2) :
    angularDrift b R p ≤ -(b.betaTwo / 8) * energy p := by
  have he := energy_nonneg p
  have hs := (imbalanceScale_bounds hb).1
  have ht : √(energy p * ‖p.2‖^2) ≤ imbalanceScale b * energy p := by
    apply (sqrt_le_iff).mpr
    refine ⟨mul_nonneg hs.le he,?_⟩
    have hh := hy.trans (mul_le_mul_of_nonneg_left
      (show ‖p.1‖^2 ≤ energy p from le_add_of_nonneg_right (sq_nonneg _))
      (imbalanceCut_bounds hb).1.le)
    rw [imbalanceCut] at hh
    linarith only [mul_le_mul_of_nonneg_left hh he]
  have hz : imbalanceScale b * (48 * b.mass) = b.betaTwo :=
    div_mul_cancel₀ _ (mul_pos (by norm_num) hb.mass_pos).ne'
  linarith only [drift_high hb hR hu,mul_le_mul_of_nonneg_right ht hb.mass_pos.le,
    congrArg (· * energy p) hz]

end FengWangKac.Boltzmann
