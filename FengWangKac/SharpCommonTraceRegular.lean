import FengWangKac.SharpCommonTraceGrowth

/-! # Regularity and contraction from a product with a weak initial trace -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac.Sharp

open HigherBernstein Common
namespace Common

variable {l L G H h p M T c r A B C : ℝ} {n : ℕ} {P : ℝ → Configuration n → ℝ}
variable {f g : Velocity → ℝ} {u : ℝ → Velocity → ℝ} {v : Velocity} {I : Word}

theorem JetTrace.initial (d : JetTrace l L G H) (hl : 0 < l) (hL : 0 < L)
    (hn : 1 ≤ n) :
    RegularInitial (tensorDensity (N := n) (d.f 0)) := by
  have hs := product_smooth (n := n) (d.smooth 0)
  refine ⟨vary_smooth hs,fun I => (joint_smooth hs I).continuous,fun I => ?_⟩
  obtain ⟨A,_,ha⟩ := d.product_growth hn I
  refine major_of_exp hl hL (d.profile 0) (d.smooth 0).continuous A fun V => ?_
  have hp := tensorDensity_pos (d.pos 0) V
  have hu := ha V
  rwa [abs_div,abs_of_pos hp,div_le_iff₀ hp] at hu

theorem JetTrace.cost_input (d : JetTrace l L G H) (hl : 0 < l) (hL : 0 < L)
    (hn : 1 ≤ n) (I : Word) {r : ℝ} (hr : 0 < r) :
    RadialInput (fun V : Configuration n =>
      |joint I (tensorDensity (d.f 0)) V / tensorDensity (d.f 0) V|^r * tensorDensity (d.f 0) V) := by
  have hs := product_smooth (n := n) (d.smooth 0)
  have hp := tensorDensity_pos (N := n) (d.pos 0)
  apply (d.cost_major hl hL hn I hr).input
  · exact (((joint_smooth hs I).continuous.div hs.continuous (fun V => (hp V).ne')).abs.rpow_const
      (fun _ => Or.inr hr.le)).mul hs.continuous
  exact fun V => mul_nonneg (by positivity) (hp V).le

theorem JetTrace.first_regular (d : JetTrace l L G H) (hl : 0 < l) (hL : 0 < L)
    (hn : 1 ≤ n)
    (hP : IsWeakKacSolution P) (h₀ : P 0 =ᵐ[volume] tensorDensity (d.f 0)) :
    ∃ g, FirstRegular hn P g ∧ ∀ t, 0 ≤ t →
      ∀ s : Velocity → ℝ, Continuous s → (∀ v, 0 < s v) → (∀ v, g t v ≤ s v) →
      ∀ I : Word, ∀ r : ℝ, 1 < r →
      Integrable (fun v => |partialD I (g t) v/s v|^r * s v) ∧
      (∫ v, |partialD I (g t) v/s v|^r * s v) ≤
        ∫ V : Configuration n, |joint I (tensorDensity (d.f 0)) V / tensorDensity (d.f 0) V|^r *
          tensorDensity (d.f 0) V := by
  have hp := tensorDensity_pos (N := n) (d.pos 0)
  obtain ⟨g,hg,hj⟩ := (d.initial hl hL hn).firstRegular hn hP h₀ fun V => (hp V).le
  refine ⟨g,hg,?_⟩
  intro t ht s hs hs' hsg I r hr
  have h := hj [] t ht
  rw [joint_nil,HigherBernstein.nil] at h
  exact (hj I t ht).power_estimate h hr hp hs' hsg hs
    (d.cost_input hl hL hn I (zero_lt_one.trans hr))

end Common

end FengWangKac.Sharp
