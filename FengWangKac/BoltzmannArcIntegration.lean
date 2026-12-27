import FengWangKac.BoltzmannTrilinear

/-! # Velocity integration of the cubic dissipation and the odd first variation -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Boltzmann

variable {b : Angular} {ε γ ν θ s t r c a L C T R m M : ℝ}
variable {σ τ ω e d : Direction} {v w y z : Velocity} {p : Pair}
variable {f g h : Velocity → ℝ} {β : ℝ → ℝ}

open Sums Higher HigherBernstein Bernstein
open scoped ContDiff

variable {P A B : Velocity → ℝ} {I J K : Word} {i j : Fin 3}
variable {n k : ℕ} {x : Spin} {L₀ K₀ Λ : ℝ}
variable {ρ : Measure ℝ} {δ : ℝ}

variable [IsFiniteMeasure ρ]

theorem arcDissipation_nonneg (hm : 0 < m) (ha : 0 < a) (h : Velocity → ℝ)
    (v : Velocity) (x : Spin) (s : ℝ) :
    0 ≤ arcDissipation a m h v x s :=
  mul_nonneg (mul_nonneg hm.le ((thermal_density ha 0).pos _).le) (jetGap_nonneg _ _ _)

theorem cubicDissipation_nonneg (hm : 0 < m) (ha : 0 < a) (h : Velocity → ℝ)
    (v : Velocity) (ρ : Measure ℝ) (γ : ℝ) :
    0 ≤ cubicDissipation ρ γ a m h v :=
  integral_nonneg fun _ => arcDissipation_nonneg hm ha h v _ _

theorem Cubic.dissipation_integrable (hc : Cubic h m L) (hγ : VerySoft γ)
    (ha : 0 < a) (v : Velocity) :
    Integrable (Function.uncurry (arcDissipation a m h v)) ((spinLaw γ).prod ρ) := by
  obtain ⟨Λ,hM⟩ := maxwell_bounds ha
  have hp := hM.base.pos
  have hm := hc.floor_pos
  have hg := hc.gap_continuous v
  have ht := (centered_smooth a).continuous
  have hd : Continuous (Function.uncurry (arcDissipation a m h v)) := by
    unfold Function.uncurry arcDissipation jetArc
    fun_prop
  let R := ((wordsThrough 3).card : ℝ) * (2*L)^2
  have hr : 0 ≤ R := by unfold R; positivity
  refine (((spinMajor_expected_prod hγ ha v ρ).scale
    (show 0 ≤ m*Λ*R by positivity)).control hd.measurable ?_).1
  rintro ⟨x,s⟩
  change |arcDissipation a m h v x s| ≤ m*Λ*R*spinMajor a v x
  rw [abs_of_nonneg (arcDissipation_nonneg hm ha _ _ _ _),arcDissipation]
  have hb := factor_weight hM.base v x (spinWeight_one x)
  rw [mul_one,abs_of_pos ((thermal_density ha 0).pos _)] at hb
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hb hm.le) (hc.gap_bound _ _)
    (jetGap_nonneg _ _ _) (mul_nonneg hm.le (mul_nonneg hp.le (spinMajor_nonneg _ _ _)))).trans_eq ?_
  unfold R
  ring

theorem motionLinear_integrable (hb : b.Folded) (hρ : ρ ≤ angleMeasure b)
    (hγ : VerySoft γ) (hP : FactorBounds P a Λ) (hA : FirstBound A L) (hB : SupBound B L)
    (v : Velocity) :
    Integrable (fun z => motionLinear P A B v z.2 z.1) ((spinLaw γ).prod ρ) := by
  have hp := hP.pos
  have hi := (spinMajor_expected_prod hγ hP.temperature v ρ).scale
    (show 0 ≤ Λ*L^2 by positivity)
  have hd := hP.smooth.continuous
  have he := hB.continuous
  have hm : Continuous (fun z : Spin × ℝ => motionLinear P A B v z.2 z.1) := by
    unfold motionLinear sideways spinTangent
    fun_prop
  refine hi.integrable.mono' hm.aestronglyMeasurable ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (angular_range hb hρ)] with z hz
  exact (Real.norm_eq_abs _).trans_le (motionLinear_bound hz hP hA hB v z.1)

theorem transport_mixed_eq (hb : b.Folded) (hρ : ρ ≤ angleMeasure b)
    (hγ : VerySoft γ) (hP : FactorBounds P a Λ) (hA : FirstBound A L) (hB : SupBound B L)
    (v : Velocity) :
    Integrable (fun x => ∫ s, mixedResidual P A B v s x ∂ρ) (spinLaw γ) ∧
    transportPart ρ γ P A B v =
      ∫ x, ∫ s, mixedResidual P A B v s x ∂ρ ∂spinLaw γ := by
  have hi := motionLinear_integrable hb hρ hγ hP hA hB v
  have hj := motion_prod_integrable (ρ := ρ) hγ hP hA.toSupBound hB v
  have hk : Integrable (fun z => mixedResidual P A B v z.2 z.1) ((spinLaw γ).prod ρ) := hj.sub hi
  refine ⟨hk.integral_prod_left,?_⟩
  have he : (∫ z, motionLinear P A B v z.2 z.1 ∂(spinLaw γ).prod ρ) = 0 := by
    rw [integral_prod_symm _ hi]
    simp only [motionLinear_zero γ hP.smooth.continuous hB.continuous A v,integral_zero]
  rw [← integral_prod _ hk]
  unfold mixedResidual transportPart
  rw [integral_sub hj hi,he,sub_zero]

end FengWangKac.Boltzmann
