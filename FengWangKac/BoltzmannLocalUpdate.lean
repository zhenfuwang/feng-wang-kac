import FengWangKac.BoltzmannLocalDetailedBalance
import FengWangKac.BoltzmannPacketReversal

/-! # A pointwise Gaussian representative for the law after one binary update -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Uniformization.Local
open JointEntropyPair Sharp Sharp.Rosenthal Sums

variable {n j : ℕ} {W : Rate} {a A c C B D d K L M R T r s t : ℝ}
variable {u : ℝ → Velocity → ℝ} {f g h ψ : Velocity → ℝ} {v w : Velocity}
variable {P J : Pair → ℝ} {p : Pair} {μ ν : Measure Velocity}
variable {ρ : ℕ → Measure Velocity} {F : ℕ → Velocity → ℝ}
variable {H : Set Velocity} {S : Set Pair} {σ : Direction}

open Packets Matching

def child (W : Rate) (L : ℝ) (f g : Velocity → ℝ) (v : Velocity) :=
  ∫ w, step W L (product f g) (v,w)

def factor (a : ℝ) := ∫ w : Velocity, exp (-a * ‖w‖^2)

theorem child_ceiling (hw : Clock W L) (hf : Ceiling f C a) (hg : Ceiling g B a)
    (hd : 0 < D) (he : C*B*factor a ≤ D) : Ceiling (child W L f g) D a := by
  refine ⟨(step_meas W L (hf.product_meas hg)).stronglyMeasurable.integral_prod_right'.measurable,
    fun _ => integral_nonneg fun _ => step_nonneg hw hf hg _, hd, hf.decay, fun v => ?_⟩
  have h : child W L f g v ≤
      ∫ w : Velocity, (C*B*exp (-a*‖v‖^2)) * exp (-a*‖w‖^2) := by
    apply le_trans (le_abs_self _)
    rw [← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le ((gaussian_integrable_velocity hf.decay).const_mul _)
    filter_upwards with w
    rw [Real.norm_of_nonneg (step_nonneg hw hf hg _)]
    refine (ceiling_step hw hf hg _).trans_eq ?_
    rw [pairBell,energy,mul_add,Real.exp_add,mul_assoc (C*B)]
  rw [integral_const_mul,mul_right_comm] at h
  exact h.trans (mul_le_mul_of_nonneg_right he (exp_pos _).le)

theorem child_law (hw : Clock W L) (hf : Ceiling f C a) (hg : Ceiling g B a) :
    velocityLaw (child W L f g) = update W L (velocityLaw f) (velocityLaw g) := by
  have hx := child_ceiling hw hf hg (lt_max_of_lt_left zero_lt_one)
    (le_max_right 1 (C*B*factor a))
  haveI : IsFiniteMeasure (velocityLaw f) := weighted_finite hf.int hf.nonneg
  haveI : IsFiniteMeasure (velocityLaw g) := weighted_finite hg.int hg.nonneg
  haveI : IsFiniteMeasure (velocityLaw (child W L f g)) := weighted_finite hx.int hx.nonneg
  haveI := hw.trial_finite (π₀ := (velocityLaw f).prod (velocityLaw g))
  haveI : IsFiniteMeasure (update W L (velocityLaw f) (velocityLaw g)) := by
    unfold update
    infer_instance
  ext H hm
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ H),
    ← ENNReal.ofReal_toReal (measure_ne_top (update W L _ _) H), ← Measure.real, ← Measure.real,
    law_mass hx.int hx.nonneg hm, ← mark_mean hm,
    hw.update_integral (mark_meas hm) (mark_norm H),
    law_pair_integral hf.int hg.int hf.nonneg hg.nonneg,
    ← product_step_symmetric hw hf hg (J := fun p => mark H p.1)
      ((mark_meas hm).comp measurable_fst) (fun p => mark_norm H p.1)]
  have hi : Integrable (fun p : Pair => mark H p.1 * step W L (product f g) p) :=
    (step_int hw hf hg).bdd_mul
    ((mark_meas hm).comp measurable_fst).aestronglyMeasurable
    ⟨1,fun p => mark_norm H p.1⟩
  congr 1
  refine Eq.trans ?_ (integral_prod _ hi).symm
  rw [← integral_indicator hm]
  apply integral_congr_ae
  filter_upwards with v
  simp only [integral_const_mul,mark]
  by_cases hv : v ∈ H <;> simp [hv,child]

end Uniformization.Local

end FengWangKac.Boltzmann
