import FengWangKac.BoltzmannSpinMoment
import FengWangKac.FluxEnvelope

/-! # Uniform moments for the two endpoints in the gain formula -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Boltzmann

variable {b : Angular} {ε γ ν θ s t r c a L C T R D m M : ℝ}
variable {σ τ ω e d : Direction} {v w y z : Velocity} {p : Pair}
variable {f g h : Velocity → ℝ} {β : ℝ → ℝ}

open Sums

@[fun_prop] theorem continuous_spoke {X : Type*} [TopologicalSpace X] {x : X → Spin}
    {s : X → ℝ} (hx : Continuous x) (hs : Continuous s) :
    Continuous (fun y => spoke (x y) (s y)) :=
  spoke_continuous.comp (hx.prodMk hs)

@[fun_prop] theorem continuous_partner {X : Type*} [TopologicalSpace X] {v : X → Velocity}
    {x : X → Spin} (hv : Continuous v) (hx : Continuous x) :
    Continuous (fun y => partner (v y) (x y)) :=
  hv.sub (continuous_spoke hx continuous_const)

@[fun_prop] theorem continuous_kick {X : Type*} [TopologicalSpace X] {s : X → ℝ}
    {x : X → Spin} (hs : Continuous s) (hx : Continuous x) :
    Continuous (fun y => kick (s y) (x y)) :=
  continuous_const.smul ((continuous_spoke hx hs).sub (continuous_spoke hx continuous_const))

@[fun_prop] theorem continuous_recoil (s : ℝ) : Continuous (recoil s) :=
  continuous_const.smul (continuous_spoke continuous_id continuous_const)

@[fun_prop] theorem continuous_spinWeight : Continuous spinWeight := by
  unfold spinWeight
  fun_prop

theorem recoil_moment (hγ : VerySoft γ) (hs : FoldAngle s) (v : Velocity)
    (hf : Measurable f) (hp : ∀ y, 0 ≤ f y)
    (hi : Expected (spinLaw γ) (fun x => spinWeight x * f (partner v x)) M) :
    Expected (spinLaw γ) (fun x => spinWeight x * f (partner v x + recoil s x)) M := by
  obtain ⟨T,hT,h₀,h₁,h₂⟩ := gain_transform hs.half_pos γ
  let H (x : Spin) := spinWeight x * f (partner v x + recoil s x)
  have hm : Measurable H := continuous_spinWeight.measurable.mul
    (hf.comp (show Continuous (fun x => partner v x + recoil s x) by fun_prop).measurable)
  have hn (x : Spin) : 0 ≤ H x := mul_nonneg (zero_le_one.trans (spinWeight_one _)) (hp _)
  have h : Expected (spinLaw γ) (H ∘ T) M := by
    refine hi.mono (hm.comp hT.measurable) (fun x => hn _) fun x => ?_
    simp only [Function.comp_apply,H,h₂,h₁,sub_add_cancel]
    refine mul_le_mul_of_nonneg_right ?_ (hp _)
    rw [spinWeight,h₀,mul_pow,spinWeight]
    have ht : cos (s/2)^2 ≤ 1 := by nlinarith [hs.half_pos,Real.cos_le_one (s/2)]
    nlinarith [mul_le_mul_of_nonneg_right ht (sq_nonneg x.1)]
  have hJ := hs.gain_ge hγ
  have hj := zero_lt_one.trans_le hJ
  have hI := (hT.integrable_comp hm.aestronglyMeasurable).mp h.integrable
  rw [integrable_smul_measure (ENNReal.ofReal_pos.mpr hj).ne' ENNReal.ofReal_ne_top] at hI
  have he := integral_preserving hT hm.aestronglyMeasurable
  rw [integral_smul_measure,smul_eq_mul,ENNReal.toReal_ofReal hj.le] at he
  exact ⟨hI,(le_mul_of_one_le_left (integral_nonneg hn) hJ).trans (he.symm.trans_le h.le)⟩

def veil (a : ℝ) (v : Velocity) := exp (-(1/(8*a)) * ‖v‖^2)

def veilCost (a γ : ℝ) := momentCost γ 1 (∫ z, veil a z)

theorem veil_pos (a : ℝ) (v : Velocity) : 0 < veil a v := exp_pos _

theorem veil_le (ha : 0 < a) (v : Velocity) : veil a v ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by simp; positivity) (sq_nonneg _))

@[fun_prop] theorem veil_continuous (a : ℝ) : Continuous (veil a) := by unfold veil; fun_prop

theorem veil_integrable (ha : 0 < a) : Integrable (veil a) :=
  gaussian_integrable_velocity (by positivity : 0 < 1/(8*a))

theorem veilCost_nonneg (a γ : ℝ) : 0 ≤ veilCost a γ :=
  momentCost_nonneg γ zero_le_one (integral_nonneg fun v => (veil_pos _ v).le)

theorem spin_veil (hγ : VerySoft γ) (ha : 0 < a) (v : Velocity) :
    Expected (spinLaw γ) (fun x => spinWeight x * veil a (partner v x)) (veilCost a γ) :=
  hγ.spin_moment v (veil_continuous a).measurable (fun _ => (veil_pos _ _).le)
    (veil_le ha) ⟨veil_integrable ha,le_rfl⟩

theorem recoil_veil (hγ : VerySoft γ) (ha : 0 < a) (hs : FoldAngle s) (v : Velocity) :
    Expected (spinLaw γ) (fun x => spinWeight x * veil a (partner v x + recoil s x))
      (veilCost a γ) :=
  recoil_moment hγ hs v (veil_continuous _).measurable (fun _ => (veil_pos _ _).le)
    (spin_veil hγ ha v)

end FengWangKac.Boltzmann
