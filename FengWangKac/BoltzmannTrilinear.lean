import FengWangKac.BoltzmannMixedArc

/-! # The regularized trilinear form and its decomposition -/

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

def trilinear (ρ : Measure ℝ) (γ : ℝ) (P A B : Velocity → ℝ) (v : Velocity) :=
  ∫ z, spinFlux P A B v z.2 z.1 ∂(spinLaw γ).prod ρ

def transportPart (ρ : Measure ℝ) (γ : ℝ) (P A B : Velocity → ℝ) (v : Velocity) :=
  ∫ z, motion P A B v z.2 z.1 ∂(spinLaw γ).prod ρ

def cubicDissipation (ρ : Measure ℝ) (γ a m : ℝ) (h : Velocity → ℝ) (v : Velocity) :=
  ∫ z, arcDissipation a m h v z.1 z.2 ∂(spinLaw γ).prod ρ

theorem spinMajor_expected (hγ : VerySoft γ) (ha : 0 < a) (v : Velocity) :
    Expected (spinLaw γ) (spinMajor a v) (veilCost a γ) :=
  spin_veil hγ ha v

theorem spinMajor_expected_prod (hγ : VerySoft γ) (ha : 0 < a) (v : Velocity)
    (ρ : Measure ℝ) [IsFiniteMeasure ρ] :
    Expected ((spinLaw γ).prod ρ) (fun z => spinMajor a v z.1) (ρ.real univ * veilCost a γ) := by
  have hi := spinMajor_expected hγ ha v
  refine ⟨hi.integrable.comp_fst _,?_⟩
  rw [integral_fun_fst,smul_eq_mul]
  exact mul_le_mul_of_nonneg_left hi.le measureReal_nonneg

variable [IsFiniteMeasure ρ]

theorem flux_integrable (hγ : VerySoft γ) (hP : FactorBounds P a Λ)
    (hA : SupBound A L) (hB : SupBound B L) (v : Velocity) :
    Integrable (fun z => spinFlux P A B v z.2 z.1) ((spinLaw γ).prod ρ) := by
  have hp := hP.pos
  have he := (spinMajor_expected_prod hγ hP.temperature v ρ).scale
    (show 0 ≤ 2*Λ*L^2 by positivity)
  have hm := flux_continuous hP.smooth.continuous hA.continuous hB.continuous
  exact (he.control (hm.measurable.comp (measurable_const.prodMk measurable_swap))
    (fun z => (abs_sub _ _).trans (flux_bound hP hA hB v z.2 z.1))).1

theorem motion_prod_integrable (hγ : VerySoft γ) (hP : FactorBounds P a Λ)
    (hA : SupBound A L) (hB : SupBound B L) (v : Velocity) :
    Integrable (fun z => motion P A B v z.2 z.1) ((spinLaw γ).prod ρ) := by
  have hp := hP.pos
  have he := (spinMajor_expected_prod hγ hP.temperature v ρ).scale
    (show 0 ≤ 2*Λ*L^2 by positivity)
  have hd := hP.smooth.continuous
  have ha := hA.continuous
  have hb := hB.continuous
  have hm : Continuous (fun z : Spin × ℝ => motion P A B v z.2 z.1) := by
    unfold motion
    fun_prop
  exact (he.control hm.measurable (fun z => motion_bound hP hA hB v z.2 z.1)).1

theorem trilinear_eq (hγ : VerySoft γ) (hP : FactorBounds P a Λ)
    (hA : SupBound A L) (hB : SupBound B L) (v : Velocity) :
    trilinear ρ γ P A B v = ∫ s, fixedIncrement γ P A B v s ∂ρ :=
  integral_prod_symm _ (flux_integrable hγ hP hA hB v)

theorem trilinear_crude (hγ : VerySoft γ) (hP : FactorBounds P a Λ)
    (hA : SupBound A L) (hB : SupBound B L) (v : Velocity) :
    |trilinear ρ γ P A B v| ≤ 2*Λ*L^2 * (ρ.real univ * veilCost a γ) := by
  have hp := hP.pos
  have he := (spinMajor_expected_prod hγ hP.temperature v ρ).scale
    (show 0 ≤ 2*Λ*L^2 by positivity)
  have hm := flux_continuous hP.smooth.continuous hA.continuous hB.continuous
  exact (he.control (hm.measurable.comp (measurable_const.prodMk measurable_swap))
    (fun z => (abs_sub _ _).trans (flux_bound hP hA hB v z.2 z.1))).2

theorem trilinear_low (hb : b.Folded) (hρ : ρ ≤ angleMeasure b)
    (hγ : VerySoft γ) (hP : FactorBounds P a Λ)
    (hA : TestBound A L) (hB : SupBound B L) (v : Velocity) :
    |trilinear ρ γ P A B v| ≤ lowCost a γ Λ L * b.betaTwo := by
  have hi : Integrable (fixedIncrement γ P A B v) ρ :=
    (flux_integrable hγ hP hA.sup hB v).integral_prod_right
  have he := (angular_expected hρ).scale (lowCost_nonneg a γ hP.pos.le L)
  rw [trilinear_eq hγ hP hA.sup hB]
  exact abs_integral_le_integral_abs.trans ((integral_mono_ae hi.abs he.integrable
    ((angular_range hb hρ).mono fun _ hs => fixedIncrement_low hγ hs hP hA hB v)).trans he.le)

theorem trilinear_split (hγ : VerySoft γ) (hP : FactorBounds P a Λ)
    (hA : SupBound A L) (hB : SupBound B L) (v : Velocity) :
    trilinear ρ γ P A B v =
      trilinear ρ γ P (fun _ => A v) B v + transportPart ρ γ P A B v := by
  have ha := (constant_test (hA.bound v)).sup
  have hi : Integrable (fixedIncrement γ P (fun _ => A v) B v) ρ :=
    (flux_integrable hγ hP ha hB v).integral_prod_right
  have hj : Integrable (fun s => ∫ x, motion P A B v s x ∂spinLaw γ) ρ :=
    (motion_prod_integrable hγ hP hA hB v).integral_prod_right
  rw [trilinear_eq hγ hP hA hB,trilinear_eq hγ hP ha hB,transportPart,
    integral_prod_symm _ (motion_prod_integrable hγ hP hA hB v),← integral_add hi hj]
  exact integral_congr_ae (ae_of_all _ (fixedIncrement_split hγ hP hA hB v))

end FengWangKac.Boltzmann
