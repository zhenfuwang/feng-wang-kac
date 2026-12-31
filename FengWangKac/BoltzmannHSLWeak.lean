import FengWangKac.BoltzmannHSLPacket

/-! # Testing the gain by reversal of the collision law -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace HSL

variable {v w x y z p h d v₀ y₀ x₀ : Velocity} {e σ : Direction} {f g ψ : Velocity → ℝ}
variable {u : ℝ → Velocity → ℝ} {A B C D E K L M R T a b c m r s t δ ε ρ τ η : ℝ}


open HardRelaxation

structure Bounded (ψ : Velocity → ℝ) (K : ℝ) : Prop where
  measurable : Measurable ψ
  nonneg : ∀ v, 0 ≤ ψ v
  le : ∀ v, ψ v ≤ K

theorem Bounded.pos (h : Bounded ψ K) : 0 ≤ K := (h.nonneg 0).trans (h.le _)

def hit (ψ : Velocity → ℝ) (p : Pair) :=
  ∫ σ, sphereRate (p,σ) * ψ (outgoing p σ).1 ∂surface

theorem hit_nonneg (h : Bounded ψ K) (p : Pair) : 0 ≤ hit ψ p :=
  integral_nonneg fun _ => mul_nonneg (sphereRate.nonneg _) (h.nonneg _)

theorem hit_meas (h : Bounded ψ K) : Measurable (hit ψ) :=
  (sphereRate.measurable.mul (h.measurable.comp
    continuous_outgoing.measurable.fst)).stronglyMeasurable.integral_prod_right'.measurable

theorem hit_int (h : Bounded ψ K) (p : Pair) :
    Integrable (fun σ => sphereRate (p,σ) * ψ (outgoing p σ).1) surface := by
  have hm := sphereRate.measurable.mul (h.measurable.comp continuous_outgoing.measurable.fst)
  have hi := (hard_integrable hardSphere_cutoff zero_lt_one p).mul_const K
  refine hi.mono' (hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (ae_of_all _ fun σ => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (sphereRate.nonneg _) (h.nonneg _))]
  exact mul_le_mul_of_nonneg_left (h.le _) (sphereRate.nonneg _)

theorem hit_le (h : Bounded ψ K) (p : Pair) : hit ψ p ≤ speed p * K := by
  refine (integral_mono (hit_int h p) ((hard_integrable hardSphere_cutoff zero_lt_one p).mul_const K)
    (fun _ => mul_le_mul_of_nonneg_left (h.le _) (sphereRate.nonneg _))).trans_eq ?_
  rw [integral_mul_const]
  change (full hardSphere 1).pair.frequency p * _ = _
  rw [hard_frequency _ zero_lt_one,hardSphere_mass,Real.rpow_one,mul_one]

def tested (f g ψ : Velocity → ℝ) (e : Event) :=
  product f g (before e) * (sphereRate e * ψ (after e).1)

theorem tested_int (hf : Piece f R) (hg : Piece g R) (hR : 0 ≤ R)
    (h : Bounded ψ K) : Integrable (tested f g ψ) events := by
  have hm : Measurable (tested f g ψ) :=
    (((hf.measurable.comp measurable_fst).mul (hg.measurable.comp measurable_snd)).comp
      measurable_fst).mul (sphereRate.measurable.mul
      (h.measurable.comp continuous_outgoing.measurable.fst))
  have hi : Integrable (product f g) := hf.integrable.mul_prod hg.integrable
  refine ((hi.comp_fst surface).mul_const (2 * R / (4 * π) * K)).mono'
    hm.aestronglyMeasurable (ae_of_all _ fun ⟨p,σ⟩ => ?_)
  change ‖product f g p * (sphereRate (p,σ) * _)‖ ≤ product f g p * _
  rcases prod_zero_or_inside hf hg p with hz|⟨h₁,h₂⟩
  · simp [hz]
  have hk := h.pos
  have hp : 0 ≤ product f g p := mul_nonneg (hf.nonneg _) (hg.nonneg _)
  rw [Real.norm_of_nonneg (mul_nonneg hp (mul_nonneg (sphereRate.nonneg _) (h.nonneg _)))]
  refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ (h.le _) (h.nonneg _) (by positivity)) hp
  rw [sphereRate,hardSphere_rate]
  exact div_le_div_of_nonneg_right ((norm_sub_le _ _).trans (by linarith)) (by positivity)

theorem product_hit_int (hf : Piece f R) (hg : Piece g R) (hR : 0 ≤ R)
    (h : Bounded ψ K) : Integrable (fun p => product f g p * hit ψ p) := by
  refine (tested_int hf hg hR h).integral_prod_left.congr (ae_of_all _ fun p => ?_)
  simp only [tested,before,after,hit,integral_const_mul]

/-- Weak formulation for two possibly different compact lower comparison functions. -/
theorem gain_weak (hf : Piece f R) (hg : Piece g R) (hR : 0 ≤ R)
    (h : Bounded ψ K) :
    (∫ v, ψ v * gain f g v) = ∫ x, ∫ y, f x * g y * hit ψ (x,y) := by
  have hi := tested_int hf hg hR h
  have hr : Integrable (fun e => tested f g ψ (reversal e)) events :=
    reversal_preserving.integrable_comp_of_integrable hi
  trans ∫ e, tested f g ψ e ∂events
  · rw [← reversal_preserving.integral_comp' _,integral_prod _ hr,
      Measure.volume_eq_prod,integral_prod _ hr.integral_prod_left]
    apply integral_congr_ae
    filter_upwards with v
    rw [gain,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with w
    rw [row,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with σ
    have he (e : Event) : sphereRate e = speed (before e) / (4 * π) := hardSphere_rate _ _
    rw [tested,before_reverse,after_reverse,he,he,before_reverse]
    simp only [before,after,speed_outgoing]
    ring
  rw [integral_prod _ hi,Measure.volume_eq_prod,integral_prod _ hi.integral_prod_left]
  simp only [tested,before,after,hit,product, integral_const_mul]

end HSL
end FengWangKac.Boltzmann
