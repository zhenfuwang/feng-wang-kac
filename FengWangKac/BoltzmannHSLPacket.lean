import FengWangKac.BoltzmannHSEOperator
import FengWangKac.BoltzmannHSLCap

/-! # Compact inputs to the hard-sphere gain -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace HSL

variable {v w x y z p h d v₀ y₀ x₀ : Velocity} {e σ : Direction} {f g ψ : Velocity → ℝ}
variable {u : ℝ → Velocity → ℝ} {A B C D E K L M R T a b c m r s t δ ε ρ τ η : ℝ}


open HardRelaxation

/-- The compact lower comparison functions need neither normalization nor smoothness. -/
structure Piece (f : Velocity → ℝ) (R : ℝ) : Prop where
  measurable : Measurable f
  nonneg : ∀ x, 0 ≤ f x
  bound : ∃ C ≥ (0:ℝ), ∀ x, f x ≤ C
  support : ∀ x, R < ‖x‖ → f x = 0

theorem Piece.integrable (hf : Piece f R) : Integrable f := by
  obtain ⟨M,hM,hfM⟩ := hf.bound
  have hi := (integrableOn_const (C := M) (μ := (volume : Measure Velocity))
    (isCompact_closedBall (0:Velocity) R).measure_ne_top).integrable_indicator
      measurableSet_closedBall
  refine hi.mono' hf.measurable.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (hf.nonneg x)]
  by_cases hx : x ∈ closedBall (0:Velocity) R
  · rw [Set.indicator_of_mem hx]; exact hfM x
  rw [Set.indicator_of_notMem hx]
  exact (hf.support x (by simpa using hx)).le

theorem Piece.mono (hf : Piece f R) (h : R ≤ D) : Piece f D :=
  ⟨hf.measurable,hf.nonneg,hf.bound,fun x hx => hf.support x (h.trans_lt hx)⟩

theorem Piece.scale (hf : Piece f R) (hc : 0 ≤ c) :
    Piece (fun x => c * f x) R := by
  obtain ⟨M,hM,hfM⟩ := hf.bound
  refine ⟨measurable_const.mul hf.measurable,fun x => mul_nonneg hc (hf.nonneg _),
    ⟨c*M,mul_nonneg hc hM,fun _ => mul_le_mul_of_nonneg_left (hfM _) hc⟩,?_⟩
  intro x hx
  rw [hf.support _ hx,mul_zero]

def radialPart (f : Velocity → ℝ) (R : ℝ) := (closedBall (0 : Velocity) R).indicator f

theorem piece_radial (hf : Measurable f) (hn : ∀ x, 0 ≤ f x)
    (hc : 0 ≤ C) (hb : ∀ x, f x ≤ C) (R : ℝ) : Piece (radialPart f R) R := by
  refine ⟨hf.indicator measurableSet_closedBall, indicator_nonneg fun x _ => hn x,
    ⟨C,hc,fun x => ?_⟩,fun x hx => indicator_of_notMem (by simpa using hx) _⟩
  exact (indicator_le_self' (fun _ _ => hn _) _).trans (hb x)

def row (f g : Velocity → ℝ) (p : Pair) :=
  ∫ σ, sphereRate (p,σ) * product f g (outgoing p σ) ∂surface

def gain (f g : Velocity → ℝ) (v : Velocity) := ∫ w, row f g (v,w)

theorem row_meas (hf : Measurable f) (hg : Measurable g) : Measurable (row f g) := by
  have hm : Measurable (fun e : Event => sphereRate e * product f g (after e)) :=
    sphereRate.measurable.mul
      (((hf.comp measurable_fst).mul (hg.comp measurable_snd)).comp continuous_outgoing.measurable)
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem gain_meas (hf : Measurable f) (hg : Measurable g) : Measurable (gain f g) :=
  (row_meas hf hg).stronglyMeasurable.integral_prod_right'.measurable

theorem row_nonneg (hf : Piece f R) (hg : Piece g R) (p : Pair) :
    0 ≤ row f g p :=
  integral_nonneg fun _ => mul_nonneg (sphereRate.nonneg _) (mul_nonneg (hf.nonneg _) (hg.nonneg _))

theorem gain_nonneg (hf : Piece f R) (hg : Piece g R) (v : Velocity) :
    0 ≤ gain f g v := integral_nonneg fun _ => row_nonneg hf hg _

theorem prod_zero_or_inside (hf : Piece f R) (hg : Piece g R) (p : Pair) :
    product f g p = 0 ∨ (‖p.1‖ ≤ R ∧ ‖p.2‖ ≤ R) := by
  by_cases h : ‖p.1‖ ≤ R ∧ ‖p.2‖ ≤ R
  · exact .inr h
  left
  rcases not_and_or.mp h with h|h
  · rw [product,hf.support _ (lt_of_not_ge h),zero_mul]
  rw [product,hg.support _ (lt_of_not_ge h),mul_zero]

theorem row_support (hf : Piece f R) (hg : Piece g R) (p : Pair) :
    row f g p = 0 ∨ (‖p.1‖ ≤ 2*R ∧ ‖p.2‖ ≤ 2*R) := by
  by_cases h : ‖p.1‖ ≤ 2*R ∧ ‖p.2‖ ≤ 2*R
  · exact .inr h
  left
  rw [row]
  apply integral_eq_zero_of_ae
  filter_upwards with σ
  rcases prod_zero_or_inside hf hg (outgoing p σ) with hz|⟨ha,hb⟩
  · rw [hz,mul_zero]; rfl
  have hR := (norm_nonneg _).trans ha
  have hs : energy p ≤ R^2+R^2 := by
    rw [← energy_outgoing p σ]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) ha 2) (pow_le_pow_left₀ (norm_nonneg _) hb 2)
  rw [energy] at hs
  exfalso
  apply h
  constructor <;> rw [← sq_le_sq₀ (norm_nonneg _) (by positivity)] <;>
    linarith [sq_nonneg ‖p.1‖,sq_nonneg ‖p.2‖,sq_nonneg R]

theorem angle_int (hf : Piece f R) (hg : Piece g R) (p : Pair) :
    Integrable (fun σ => sphereRate (p,σ) * product f g (outgoing p σ)) surface := by
  obtain ⟨U,hU,hu⟩ := hf.bound
  obtain ⟨V,hV,hv⟩ := hg.bound
  have hm : Measurable (fun e : Event => sphereRate e * product f g (after e)) :=
    sphereRate.measurable.mul
      (((hf.measurable.comp measurable_fst).mul (hg.measurable.comp measurable_snd)).comp
        continuous_outgoing.measurable)
  refine ((hard_integrable hardSphere_cutoff zero_lt_one p).mul_const (U*V)).mono'
    ((hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable) (ae_of_all _ fun σ => ?_)
  rw [product,Real.norm_of_nonneg (mul_nonneg (sphereRate.nonneg _)
    (mul_nonneg (hf.nonneg _) (hg.nonneg _)))]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (hu _) (hv _) (hg.nonneg _) hU)
    (sphereRate.nonneg _)

theorem row_bound (hf : Piece f R) (hg : Piece g R) (hC : 0 ≤ C)
    (hh : ∀ v, f v ≤ C) (hh' : ∀ w, g w ≤ D) (p : Pair) :
    row f g p ≤ speed p * (C * D) := by
  have hi := (hard_integrable hardSphere_cutoff zero_lt_one p).mul_const (C*D)
  refine (integral_mono (angle_int hf hg p) hi (fun _ => mul_le_mul_of_nonneg_left
    (mul_le_mul (hh _) (hh' _) (hg.nonneg _) hC) (sphereRate.nonneg _))).trans_eq ?_
  rw [integral_mul_const]
  change (full hardSphere 1).pair.frequency p * _ = _
  rw [hard_frequency _ zero_lt_one,hardSphere_mass,Real.rpow_one,mul_one]

theorem row_piece (hf : Piece f R) (hg : Piece g R) (hR : 0 ≤ R) :
    ∃ M ≥ (0:ℝ), ∀ v : Velocity,
      Piece (fun w => row f g (v,w)) (2*R) ∧ ∀ w, row f g (v,w) ≤ M := by
  obtain ⟨U,hU,hu⟩ := hf.bound
  obtain ⟨V,hV,hv⟩ := hg.bound
  have he (x y : Velocity) : row f g (x,y) ≤ 4*R*(U*V) := by
    rcases row_support hf hg (x,y) with hz|⟨hx,hy⟩
    · rw [hz]; positivity
    refine (row_bound hf hg hU hu hv _).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact (norm_sub_le x y).trans (by linarith)
  refine ⟨4*R*(U*V),by positivity,fun v => ⟨⟨(row_meas hf.measurable hg.measurable).comp
    (measurable_const.prodMk measurable_id),fun _ => row_nonneg hf hg _,
    ⟨_,by positivity,he v⟩,fun w hw => ?_⟩,he v⟩⟩
  exact (row_support hf hg (v,w)).resolve_right fun h => not_le.mpr hw h.2

theorem row_int (hf : Piece f R) (hg : Piece g R) (hR : 0 ≤ R) (v : Velocity) :
    Integrable (fun w => row f g (v,w)) := by
  obtain ⟨M,_,h⟩ := row_piece hf hg hR
  exact (h v).1.integrable

theorem gain_piece (hf : Piece f R) (hg : Piece g R) (hR : 0 ≤ R) :
    Piece (gain f g) (2*R) := by
  obtain ⟨M,hM,h⟩ := row_piece hf hg hR
  refine ⟨gain_meas hf.measurable hg.measurable,gain_nonneg hf hg,?_,fun x hx => ?_⟩
  · let H := radialPart (fun _ => M) (2*R)
    have hi : Piece H (2*R) := piece_radial measurable_const (fun _ => hM) hM (fun _ => le_rfl) _
    refine ⟨∫ w, H w,integral_nonneg hi.nonneg,fun v => integral_mono (h v).1.integrable
      hi.integrable (fun w => ?_)⟩
    by_cases hw : w ∈ closedBall (0:Velocity) (2*R)
    · rw [show H w = M from indicator_of_mem hw _]
      exact (h v).2 w
    exact ((h v).1.support w (by simpa using hw)).le.trans (hi.nonneg _)
  unfold gain
  refine integral_eq_zero_of_ae (ae_of_all _ fun y => ?_)
  exact (row_support hf hg (x,y)).resolve_right fun h => not_le.mpr hx h.1

end HSL
end FengWangKac.Boltzmann
