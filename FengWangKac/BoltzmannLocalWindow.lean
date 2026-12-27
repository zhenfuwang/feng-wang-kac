import FengWangKac.BoltzmannLocalTree
import FengWangKac.BoltzmannSoftSolution

/-! # A common interval for pointwise summation of the Wild series -/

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

def expansion (L : ℝ) (F : ℕ → Velocity → ℝ) (t : ℝ) (v : Velocity) :=
  ∑' n, wildCoeff (1-exp (-L*t)) n * F n v

structure Control (W : Rate) (L : ℝ) (F : ℕ → Velocity → ℝ) (C a D T : ℝ) : Prop where
  clock : Clock W L
  ceiling : ∀ n, Ceiling (F n) (C*D^n) a
  scale : 1 ≤ D
  time : 0 < T
  small : ∀ t ∈ Icc 0 T, (1-exp (-L*t))*D ≤ 1/2

theorem window (hw : Clock W L) (hf : ∀ n, Ceiling (F n) (C*D^n) a) (hd : 1 ≤ D) :
    ∃ T, Control W L F C a D T := by
  have h : ∀ᶠ t : ℝ in 𝓝 (0:ℝ), (1-exp (-L*t))*D < 1/2 := by
    have hc : Continuous (fun t : ℝ => (1-exp (-L*t))*D) := by fun_prop
    exact hc.continuousAt.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨δ,hδ,hh⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨δ/2,hw,hf,hd,half_pos hδ,fun t ht => (hh (y := t) ?_).le⟩
  rw [Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
  exact ht.2.trans_lt (half_lt_self hδ)

namespace Control

variable (h : Control W L F C a D T)
include h

theorem amplitude : 0 < C := by simpa using (h.ceiling 0).amplitude

theorem positive (ht : t ∈ Icc 0 T) (v : Velocity) (n : ℕ) :
    0 ≤ wildCoeff (1-exp (-L*t)) n * F n v :=
  mul_nonneg (wildCoeff_nonneg (parameter_range h.clock ht.1) n) ((h.ceiling n).nonneg _)

theorem majorant (ht : t ∈ Icc 0 T) (v : Velocity) (n : ℕ) :
    ‖wildCoeff (1-exp (-L*t)) n * F n v‖ ≤ (1/2:ℝ)^n * bell C a v := by
  have hr := parameter_range h.clock ht.1
  have hd := zero_lt_one.trans_le h.scale
  have hc := h.amplitude
  rw [Real.norm_of_nonneg (h.positive ht v n)]
  refine (mul_le_mul_of_nonneg_left ((h.ceiling n).upper v) (wildCoeff_nonneg hr n)).trans ?_
  let r := 1-exp (-L*t)
  calc
    _ = (1-r)*((r*D)^n * bell C a v) := by unfold wildCoeff bell r; rw [mul_pow]; ring
    _ ≤ (r*D)^n * bell C a v := mul_le_of_le_one_left
      (mul_nonneg (pow_nonneg (mul_nonneg hr.1 hd.le) _) (mul_nonneg hc.le (exp_pos _).le))
      (sub_le_self _ hr.1)
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (mul_nonneg hr.1 hd.le) (h.small t ht) _) (mul_nonneg hc.le (exp_pos _).le)

omit h in
theorem geometric (C a : ℝ) (v : Velocity) :
    HasSum (fun n : ℕ => (1/2:ℝ)^n * bell C a v) (bell (2*C) a v) := by
  convert (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_right
    (bell C a v) using 1
  unfold bell
  ring

theorem summable (ht : t ∈ Icc 0 T) (v : Velocity) :
    Summable fun n => wildCoeff (1-exp (-L*t)) n * F n v :=
  Summable.of_norm_bounded (geometric C a v).summable (h.majorant ht v)

end Control

end Uniformization.Local

end FengWangKac.Boltzmann
