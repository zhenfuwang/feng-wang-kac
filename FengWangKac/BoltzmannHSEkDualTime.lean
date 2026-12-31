import FengWangKac.BoltzmannHSEkDuality

/-! # A uniform three-halves time modulus under the same Fisher hypotheses -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Fisher.Temporal
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.ClassicalUpgrade

variable {v w z : Velocity} {f g : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {B C D I K L M T a c A s t r γ ν₀ l Λ : ℝ}
variable {β : ℝ → ℝ} {b : Angular} {X : Spin}

namespace Dual

def constant (b : Angular) (γ : ℝ) (f : Velocity → ℝ) := cap b γ (cubicCap f) (information f)

theorem regular_estimate (hu : LogSolution b γ u T c C a A L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1) (hγ : VerySoft γ)
    (hg : SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ) (ht : t ∈ Icc 0 T) :
    Expected volume (fun v => |softQ b γ (u t) v| ^ (3/2:ℝ))
      (constant b γ (u 0) ^ (3/2:ℝ)) :=
  estimate (hu.slice t ht) hγ (firstMoment hb hν) (regular_cubic hu hb hγ hg hd ht)
    (regular_antitone hu hb hγ hg hd (left_mem_Icc.mpr hu.time) ht ht.1)

/-- The estimate is uniform in the stopping time. Its constant contains only
initial Fisher information and the parameters of the collision law. -/
theorem lipschitz (hu : LogSolution b γ u T c C a A L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1) (hγ : VerySoft γ)
    (hg : SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    Expected volume (fun v => |u s v - u t v| ^ (3/2:ℝ))
      ((constant b γ (u 0) * |s-t|) ^ (3/2:ℝ)) := by
  have hs' := hu.slice s hs
  have ht' := hu.slice t ht
  have hn : 0 ≤ constant b γ (u 0) :=
    mul_nonneg (by norm_num) (mul_nonneg
      (mul_nonneg zero_le_two (unitCost_nonneg hs' (regular_cubic hu hb hγ hg hd hs)
        (regular_antitone hu hb hγ hg hd (left_mem_Icc.mpr hu.time) hs hs.1) γ))
        (firstMoment hb hν).nonneg)
  refine duality (hs'.continuous.measurable.sub ht'.continuous.measurable).abs
    (hs'.density.integrable.sub' ht'.density.integrable).abs (fun v => abs_nonneg _)
    (M := C+C) ?_ (mul_nonneg hn (abs_nonneg _)) ?_
  · intro v
    refine (abs_sub _ _).trans ?_
    rw [abs_of_pos (hs'.density.pos v),abs_of_pos (ht'.density.pos v)]
    exact add_le_add (hs'.bounds.upper_const _) (ht'.bounds.upper_const _)
  intro g hG
  have hm := measurable_softQ b γ hu.curve.measurable
  have he := interval
    (P := fun x : ℝ × Velocity => |softQ b γ (freeze u T x.1) x.2| * g x.2)
    (s := s) (t := t) (K := constant b γ (u 0))
    (hm.abs.mul (hG.meas.comp measurable_snd))
    (fun x => mul_nonneg (abs_nonneg _) (hG.nn _))
    (fun r hr => by
      have hr' := uIcc_subset_Icc hs ht hr
      simp only [freeze_eq u hr']
      exact tested_collision (hu.slice r hr') hγ (firstMoment hb hν)
        (regular_cubic hu hb hγ hg hd hr')
        (regular_antitone hu hb hγ hg hd (left_mem_Icc.mpr hu.time) hr' hr'.1) hG)
  refine he.mono ((((hu.slice s hs).continuous.measurable.sub
    (hu.slice t ht).continuous.measurable).abs).mul hG.meas)
    (fun v => mul_nonneg (abs_nonneg _) (hG.nn _)) ?_
  intro v
  dsimp only
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right (pointwise hu hs ht v) (hG.nn v)

end Dual

end Fisher.Temporal
end FengWangKac.Boltzmann
