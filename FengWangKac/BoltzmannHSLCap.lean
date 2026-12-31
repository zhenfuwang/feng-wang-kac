import FengWangKac.BoltzmannOutwardBall

/-! # Spherical caps by disintegration over a short shell -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace HSL

variable {v w x y z p h d v₀ y₀ x₀ : Velocity} {e σ : Direction} {f g ψ : Velocity → ℝ}
variable {u : ℝ → Velocity → ℝ} {A B C D E K L M R T a b c m r s t δ ε ρ τ η : ℝ}


/-- Cap in chord distance. -/
def cap (x : Velocity) (r : ℝ) := {σ : Direction | ‖(σ : Velocity) - x‖ ≤ r}

theorem cap_meas (x : Velocity) (r : ℝ) : MeasurableSet (cap x r) :=
  measurableSet_le (measurable_subtype_coe.sub measurable_const).norm measurable_const

private theorem shell_mass (hr : 0 < r) (hu : r ≤ 1) :
    ∃ J : Set Radius, radial J ≠ ∞ ∧ radial.real J ∈ Icc r (2*r) ∧
      (∀ t : Radius, |(t:ℝ)-1| ≤ r/3 → t ∈ J) ∧
      (∀ t ∈ J, |(t:ℝ)-1| ≤ r) := by
  let u : Radius := ⟨1+r/2,by change 0 < 1+r/2; positivity⟩
  let l : Radius := ⟨1-r/2,by change 0 < 1-r/2; linarith⟩
  have hle : l ≤ u := by change 1-r/2 ≤ 1+r/2; linarith
  have hb : radial (Iio u) ≠ ∞ := by
    rw [radial,Measure.volumeIoiPow_apply_Iio]
    exact ENNReal.ofReal_ne_top
  refine ⟨Iio u \ Iio l,ne_top_of_le_ne_top hb (measure_mono diff_subset),?_,?_,?_⟩
  · rw [measureReal_diff (Iio_subset_Iio hle) measurableSet_Iio hb]
    have H (t : Radius) : radial.real (Iio t) = (t:ℝ)^3/3 := by
      have hp : 0 < (t:ℝ) := t.property
      rw [radial,Measure.real,Measure.volumeIoiPow_apply_Iio,ENNReal.toReal_ofReal (by positivity)]
      norm_num
    rw [H,H]
    dsimp [l,u]
    constructor <;> linarith only [hr,
      mul_le_of_le_one_right hr.le (pow_le_one₀ hr.le hu (n := 2)),pow_pos hr 3]
  · intro t ht
    change (t:ℝ) < 1+r/2 ∧ ¬(t:ℝ) < 1-r/2
    rw [abs_le] at ht
    constructor <;> linarith
  intro t ht
  change (t:ℝ) < 1+r/2 ∧ ¬(t:ℝ) < 1-r/2 at ht
  rw [abs_le]
  constructor <;> linarith

private theorem ray_diff (σ : Direction) (t : Radius) :
    ‖(t:ℝ) • (σ:Velocity) - (σ:Velocity)‖ = |(t:ℝ)-1| := by
  rw [show (t:ℝ) • (σ:Velocity) - (σ:Velocity) = ((t:ℝ)-1) • (σ:Velocity) by module,
    norm_smul,unit_norm,mul_one,Real.norm_eq_abs]

/-- Uniform two-sided area estimates, including arbitrarily small radii. -/
theorem cap_area (hx : ‖x‖ = 1) (hr : 0 < r) (hu : r ≤ 1) :
    surface.real (cap x r) ∈ Icc (π/64*r^2) (12*π*r^2) := by
  obtain ⟨J,hJ,hm,h₁,h₂⟩ := shell_mass hr hu
  let G := fun p : Direction × Radius => (p.2:ℝ) • (p.1:Velocity)
  let μ := surface.prod radial
  have hG (R : ℝ) : μ.real (G ⁻¹' closedBall x R) = volume.real (closedBall x R) :=
    polar_preserving.measureReal_preimage measurableSet_closedBall.nullMeasurableSet
  have hp (R : ℝ) : μ (G ⁻¹' closedBall x R) ≠ ∞ :=
    (polar_preserving.measure_preimage measurableSet_closedBall.nullMeasurableSet).trans_ne
      measure_closedBall_lt_top.ne
  have hb : μ (cap x r ×ˢ J) ≠ ∞ := by
    rw [show μ = surface.prod radial from rfl,Measure.prod_prod]
    exact ENNReal.mul_ne_top (measure_ne_top _ _) hJ
  have h₃ : G ⁻¹' closedBall x (r/3) ⊆ cap x r ×ˢ J := by
    rintro ⟨σ,t⟩ ht
    rw [mem_preimage,mem_closedBall,dist_eq_norm] at ht
    have ht' := (abs_norm_sub_norm_le _ _).trans ht
    rw [hx,show ‖G (σ,t)‖ = (t:ℝ) by
      dsimp [G]; rw [norm_smul,unit_norm,mul_one,Real.norm_of_nonneg t.property.le]] at ht'
    refine ⟨?_,h₁ t ht'⟩
    change ‖(σ:Velocity) - x‖ ≤ r
    refine (norm_sub_le_norm_sub_add_norm_sub _ (G (σ,t)) _).trans ?_
    rw [norm_sub_rev (σ:Velocity),show ‖G (σ,t)-(σ:Velocity)‖ = _ from ray_diff σ t]
    linarith
  have h₄ : cap x r ×ˢ J ⊆ G ⁻¹' closedBall x (2*r) := by
    rintro ⟨σ,t⟩ ⟨hs,ht⟩
    rw [mem_preimage,mem_closedBall,dist_eq_norm]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (σ:Velocity) _).trans ?_
    rw [show ‖G (σ,t)-(σ:Velocity)‖ = _ from ray_diff σ t,two_mul]
    exact add_le_add (h₂ t ht) hs
  have hl := measureReal_mono h₃ hb
  have hh := measureReal_mono h₄ (hp _)
  dsimp only [μ] at hl hh hG
  rw [hG,volume_velocity_ball x (by positivity),measureReal_prod_prod] at hl hh
  have hnn := measureReal_nonneg (μ := surface) (s := cap x r)
  constructor
  · apply (mul_le_mul_iff_right₀ hr).mp
    linarith only [hl,mul_le_mul_of_nonneg_left hm.2 hnn,
      show 0 ≤ π*r^3 by positivity]
  apply (mul_le_mul_iff_right₀ hr).mp
  linarith only [hh,mul_le_mul_of_nonneg_left hm.1 hnn,show 0 ≤ π*r^3 by positivity]

end HSL
end FengWangKac.Boltzmann
