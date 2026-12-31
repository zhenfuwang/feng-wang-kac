import FengWangKac.BoltzmannHSUtStrong

/-! # Radial estimates for rotating square roots of product densities -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology InnerProductSpace

namespace FengWangKac.Boltzmann.Continuation.Viscosity.TimeScore
open Fisher Fisher.Temporal JointEntropyPair Sharp Sums Appendix LongTime
open Appendix.ClassicalUpgrade

variable {c C a A L B K M R U T t s d δ ε τ γ l D ν₀ κ η ρ θ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n m r k j : ℕ} {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {W W' : Rate} {V : Configuration n} {F G : Configuration n → ℝ}
variable {p : Pair} {x : Event} {Z : ℝ → ℝ}
variable {I J : ℝ} {X : Spin}
def leg (g f : Velocity → ℝ) (p : Pair) := speed p * g p.1 * f p.2

def actionDensity (f : Velocity → ℝ) (p : Pair) :=
  leg (energyDensity (amplitude f)) f p + leg (energyDensity (amplitude f)) f p.swap

theorem radial_expected {H : Pair → ℝ} (γ : ℝ) {K : ℝ} :
    Expected (radialPairs γ) H K ↔ Expected volume (fun p => speed p ^ γ * H p) K := by
  have hm := radialPairs_meas γ
  have he : ∀ᵐ p ∂volume, ENNReal.ofReal (speed p ^ γ) < ∞ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hEq (μ : Measure Pair) (F : Pair → ℝ) :
      Expected μ F K ↔ Integrable F μ ∧ (∫ x, F x ∂μ) ≤ K :=
    ⟨fun h => ⟨h.integrable,h.le⟩,fun h => ⟨h.1,h.2⟩⟩
  rw [hEq,hEq]
  rw [radialPairs,integrable_withDensity_iff_integrable_smul' hm he,
    integral_withDensity_eq_integral_toReal_smul hm he]
  simp only [smul_eq_mul,ENNReal.toReal_ofReal (Real.rpow_nonneg (speed_nonneg _) γ)]

theorem leg_measurable (hg : Measurable g) (hf : Measurable f) :
    Measurable (leg g f) := continuous_speed.measurable.mul (hg.comp measurable_fst)
      |>.mul (hf.comp measurable_snd)

theorem leg_nonneg (hg : ∀ v, 0 ≤ g v) (hf : PositiveDensity f) (p : Pair) :
    0 ≤ leg g f p :=
  mul_nonneg (mul_nonneg (speed_nonneg _) (hg _)) (hf.pos _).le

theorem leg_expected (hf : LogSlice f c C a A L) (hγ : VerySoft γ)
    (hB : Expected volume (fun v => f v^3) B) (hg : Fisher.Temporal.Dual.Control g M) :
    Expected (radialPairs γ) (leg g f) (Temporal.kernel γ B * M) := by
  rw [radial_expected,Measure.volume_eq_prod]
  refine Temporal.joint ((continuous_speed.measurable.pow_const _).mul
    (leg_measurable hg.meas hf.continuous.measurable)) (fun p =>
      mul_nonneg (Real.rpow_nonneg (speed_nonneg _) _) (leg_nonneg hg.nn hf.density p))
    (hg.avg.scale (Temporal.kernel_nonneg hf hγ hB)) (ae_of_all _ fun v => ?_)
  rw [mul_comm]
  have he := (Temporal.translated hf hγ hB v).scale (hg.nn v)
  convert he using 1
  funext w
  simp only [leg,speed,relative]
  ring

theorem energy_meas (hf : LogSlice f c C a A L) :
    Measurable (energyDensity (amplitude f)) :=
  (((amplitude_c1 hf).continuous_fderiv le_rfl).norm.pow 2).measurable

theorem energy_control (hf : LogSlice f c C a A L) (hi : information f ≤ I) :
    Fisher.Temporal.Dual.Control (energyDensity (amplitude f)) (I/4) := by
  refine ⟨energy_meas hf,fun _ => sq_nonneg _,amplitude_energy_int hf,?_⟩
  unfold information at hi
  linarith

theorem action_measure (hf : LogSlice f c C a A L) :
    Measurable (actionDensity f) := by
  have hm := leg_measurable (energy_meas hf) hf.continuous.measurable
  exact hm.add (hm.comp measurable_swap)

theorem action_nonneg (hf : PositiveDensity f) (p : Pair) : 0 ≤ actionDensity f p :=
  add_nonneg (leg_nonneg (fun _ => sq_nonneg _) hf _) (leg_nonneg (fun _ => sq_nonneg _) hf _)

theorem action_expected (hf : LogSlice f c C a A L) (hγ : VerySoft γ)
    (hB : Expected volume (fun v => f v^3) B) (hi : information f ≤ I) :
    Expected (radialPairs γ) (actionDensity f) (Temporal.kernel γ B * (I/2)) := by
  have hh := leg_expected hf hγ hB (energy_control hf hi)
  rw [radial_expected,Measure.volume_eq_prod] at hh ⊢
  have hv := hh.add (Temporal.reverse hh)
  simp only [actionDensity,mul_add]
  simp only [speed_swap] at hv
  exact hv.trans (by linarith)

theorem orbit_cost {H : Pair → ℝ} (h : Expected (radialPairs γ) H M) (s : ℝ) :
    Expected ((spinLaw γ).prod volume) (fun z => H (orbit s z)) M := by
  have he := orbit_preserving γ s
  exact ⟨he.integrable_comp_of_integrable h.integrable,
    (integral_preserving he h.integrable.aestronglyMeasurable).trans_le h.le⟩

theorem orbit_speed (s : ℝ) (z : Spin × Velocity) : speed (orbit s z) = |z.1.1| := by
  have he : relative (orbit s z) = spoke z.1 s := by
    simp only [orbit,relative,kick,partner]
    module
  rw [speed,he,spoke_norm]

def price (f g : Velocity → ℝ) (s : ℝ) (z : Spin × Velocity) :=
  leg (fun v => g v ^ 2) f (orbit 0 z) + actionDensity f (orbit s z)

theorem price_nonneg (hf : PositiveDensity f) (g : Velocity → ℝ) (s : ℝ) (z : Spin × Velocity) :
    0 ≤ price f g s z :=
  add_nonneg (leg_nonneg (fun _ => sq_nonneg _) hf _) (action_nonneg hf _)

theorem price_joint (hf : LogSlice f c C a A L) (hg : Measurable g) :
    Measurable (Function.uncurry (price f g)) :=
  ((leg_measurable (hg.pow_const 2) hf.continuous.measurable).comp
    (orbit_meas.comp (measurable_const.prodMk measurable_snd))).add
      ((action_measure hf).comp orbit_meas)

theorem price_expected (hf : LogSlice f c C a A L) (hγ : VerySoft γ)
    (hB : Expected volume (fun v => f v^3) B) (hi : information f ≤ I)
    (hm : Measurable g) (hg : Expected volume (fun v => g v^2) 1) (s : ℝ) :
    Expected ((spinLaw γ).prod volume) (price f g s) (Temporal.kernel γ B * (1 + I/2)) := by
  have hh := orbit_cost (leg_expected hf hγ hB
    (show Fisher.Temporal.Dual.Control _ 1 from
      ⟨hm.pow_const 2,fun _ => sq_nonneg _,hg⟩)) 0
  exact (hh.add (orbit_cost (action_expected hf hγ hB hi) s)).trans (by linarith)

end FengWangKac.Boltzmann.Continuation.Viscosity.TimeScore
