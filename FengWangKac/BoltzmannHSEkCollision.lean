import FengWangKac.BoltzmannHSEkDrift

/-! # Uniform L¹ control of the very soft collision operator with a finite angular first moment -/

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

def price (b : Angular) (γ B I : ℝ) := (1/2:ℝ) * (4*cost γ B I * ClassicalUpgrade.moment b)

theorem collision (hf : LogSlice f c C a A L) (hγ : VerySoft γ)
    (hb : FirstMoment b) (hB : Expected volume (fun v => f v^3) B)
    (hi : information f ≤ I) :
    Expected volume (fun v => |softQ b γ f v|) (price b γ B I) := by
  have h₀ : Expected (angleMeasure b) (fun s => s) (ClassicalUpgrade.moment b) :=
    ⟨hb.first,le_rfl⟩
  have hm := h₀.scale (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (cost_nonneg hf hγ hB hi))
  have h := joint (drift_measurable hf γ).abs (fun x => abs_nonneg _) hm
    ((angleMeasure_range hb.folded).mono (fun s hs => drift hf hγ hB hi hs.1.le))
  have hp := (average_abs (P := fun x => Decay.angularDrift γ f x.2 x.1) h).scale
    (by norm_num : (0:ℝ) ≤ 1/2)
  have h₂ : Decay.Second (2*4) f (secondPrice C a L 8) := slice_second hf 8
  rw [← Decay.collision_self b γ hf.density]
  refine hp.mono (Decay.collision_meas _ hf.continuous.measurable
    hf.continuous.measurable).abs (fun _ => abs_nonneg _) (fun v => ?_)
  rw [(h₂.frame hb.folded hγ le_rfl v).2,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  exact mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (by norm_num)

def bound (b : Angular) (γ : ℝ) (f : Velocity → ℝ) :=
  price b γ (cubicCap f) (information f)

theorem regular (hu : LogSolution b γ u T c C a A L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1) (hγ : VerySoft γ)
    (hg : SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ) (ht : t ∈ Icc 0 T) :
    Expected volume (fun v => |softQ b γ (u t) v|) (bound b γ (u 0)) :=
  collision (hu.slice t ht) hγ (firstMoment hb hν) (regular_cubic hu hb hγ hg hd ht)
    (regular_antitone hu hb hγ hg hd (left_mem_Icc.mpr hu.time) ht ht.1)

end Fisher.Temporal
end FengWangKac.Boltzmann
