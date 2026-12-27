import FengWangKac.BoltzmannLocalWindow

/-! # Pointwise time continuity and two Gaussian bounds for the Wild expansion -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Uniformization.Local
open JointEntropyPair Sharp Sharp.Rosenthal Sums

variable {n j : ℕ} {W : Rate} {a A c C B D d K L M R T r s t : ℝ}
variable {u : ℝ → Velocity → ℝ} {f g ψ : Velocity → ℝ} {v w : Velocity}
variable {P J : Pair → ℝ} {p : Pair} {μ ν : Measure Velocity}
variable {ρ : ℕ → Measure Velocity} {F : ℕ → Velocity → ℝ}
variable {H : Set Velocity} {S : Set Pair} {σ : Direction}

theorem expansion_zero (L : ℝ) (F : ℕ → Velocity → ℝ) : expansion L F 0 = F 0 := by
  funext v
  rw [expansion,tsum_eq_single 0]
  · simp [wildCoeff]
  intro i hi
  simp [wildCoeff,zero_pow hi]

namespace Control

variable (h : Control W L F C a D T)
include h

theorem continuous (v : Velocity) : ContinuousOn (fun t => expansion L F t v) (Icc 0 T) := by
  apply continuousOn_tsum _ (geometric C a v).summable (fun n _ ht => h.majorant ht v n)
  intro n
  unfold wildCoeff
  fun_prop

theorem measurable : Measurable (Function.uncurry (freeze (expansion L F) T)) := by
  let g (n : ℕ) (z : ℝ × Velocity) := wildCoeff (1-exp (-L*min T (max z.1 0))) n * F n z.2
  have hg (n : ℕ) : Measurable (g n) := by
    refine Measurable.mul ?_ ((h.ceiling n).measurable.comp measurable_snd)
    unfold wildCoeff
    fun_prop
  have hm (n : ℕ) : Measurable (fun z => ∑ i ∈ Finset.range n, g i z) :=
    Finset.measurable_sum _ fun i _ => hg i
  refine measurable_of_tendsto_metrizable' atTop hm (tendsto_pi_nhds.mpr ?_)
  intro z
  exact (h.summable (t := min T (max z.1 0))
    ⟨le_min h.time.le (le_max_right _ _),min_le_left _ _⟩ z.2).hasSum.tendsto_sum_nat

theorem law (he : ∀ n, velocityLaw (F n) = tree W L μ n) (ht : t ∈ Icc 0 T) :
    velocityLaw (expansion L F t) = trajectory W L μ t :=
  mixture_law (wildCoeff_nonneg (parameter_range h.clock ht.1))
    (fun i => (h.ceiling i).measurable) (fun i => (h.ceiling i).nonneg)
    (h.summable ht) he

theorem upper (ht : t ∈ Icc 0 T) (v : Velocity) :
    expansion L F t v ≤ bell (2*C) a v := by
  refine ((h.summable ht v).tsum_le_tsum (fun n => ?_)
    (geometric C a v).summable).trans_eq (geometric C a v).tsum_eq
  exact (le_abs_self _).trans (h.majorant ht v n)

theorem lower (hb : TwoGaussians (F 0) c C a A) (ht : t ∈ Icc 0 T) (v : Velocity) :
    bell (exp (-L*T)*c) A v ≤ expansion L F t v := by
  refine le_trans ?_ ((h.summable ht v).le_tsum 0
    (fun n _ => h.positive ht v n))
  rw [wildCoeff,pow_zero,mul_one,sub_sub_cancel,bell,mul_assoc]
  exact mul_le_mul (exp_le_exp.mpr (mul_le_mul_of_nonpos_left ht.2
    (neg_nonpos.mpr h.clock.positive.le))) (hb.lower v)
    (mul_nonneg hb.lower_pos.le (exp_pos _).le) (exp_pos _).le

theorem bounds (hb : TwoGaussians (F 0) c C a A) (ht : t ∈ Icc 0 T) :
    TwoGaussians (expansion L F t) (exp (-L*T)*c) (2*C) a A :=
  ⟨mul_pos (exp_pos _) hb.lower_pos,mul_pos two_pos hb.upper_pos,hb.decay,hb.exponent,
    h.lower hb ht,h.upper ht⟩

end Control

end Uniformization.Local

end FengWangKac.Boltzmann
