import FengWangKac.BoltzmannInvariantTest
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # The weak equation for a bounded-frequency particle law -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann

variable {n : ℕ} {i j : Fin n} {W W' : Rate} {L M : ℝ}
variable {F G : Configuration n → ℝ} {x y : State n} {t : ℝ}

theorem master_derivative (hn : 2 ≤ n) (hw : W.pair.Bounded L) (x : State n)
    (hg : MemLp G 2) (t : ℝ) :
    HasDerivAt (fun s => ∫ V, G V * (particleForm hn hw).flow s x V)
      (∫ V, (particleForm hn hw).flow t x V * master W G V) t := by
  have hd := ((particleForm hn hw).derivative x t).inner ℝ (hasDerivAt_const t (hg.toLp G))
  simp only [inner_zero_right,zero_add,inner_neg_left,particle_test hn hw _ hg,neg_neg] at hd
  simp only [test_eq _ hg] at hd
  exact hd

theorem master_continuous (hn : 2 ≤ n) (hw : W.pair.Bounded L) (x : State n)
    (hg : MemLp G 2) :
    Continuous (fun t => ∫ V, (particleForm hn hw).flow t x V * master W G V) := by
  have hc := (((particleForm hn hw).op.continuous.comp
    ((particleForm hn hw).continuous x)).inner
      (𝕜 := ℝ) (continuous_const (y := hg.toLp G))).neg
  simp only [Function.comp_def,particle_test hn hw _ hg,neg_neg] at hc
  exact hc

theorem master_weak (hn : 2 ≤ n) (hw : W.pair.Bounded L) (x : State n)
    (hg : MemLp G 2) (t : ℝ) :
    (∫ V, G V * (particleForm hn hw).flow t x V) = (∫ V, G V * x V) +
      ∫ s in (0:ℝ)..t, ∫ V, (particleForm hn hw).flow s x V * master W G V := by
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => master_derivative hn hw x hg s)
    ((master_continuous hn hw x hg).intervalIntegrable 0 t)
  rw [he,Form.flow_zero,add_sub_cancel]

end FengWangKac.Boltzmann
