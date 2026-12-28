import FengWangKac.BoltzmannLongWeakClass
import FengWangKac.BoltzmannPacketDilation

/-! # Velocity centering, temperature rescaling and preservation of mass and distance -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace LongTime
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}

def affineVelocity (w : Velocity) (r : ℝ) (v : Velocity) := w+r • v

def rescale (w : Velocity) (r : ℝ) (f : Velocity → ℝ) (v : Velocity) :=
  r^3 * f (affineVelocity w r v)

def rescaledFlow (w : Velocity) (r : ℝ) (u : ℝ → Velocity → ℝ) (t : ℝ) :=
  rescale w r (u t)

theorem rescale_integrable (hr : 0 < r) (hf : Measurable f) (hi : Integrable f)
    (w : Velocity) : Integrable (rescale w r f) :=
  Packets.dilate_integrable (f := fun z => f (w+z)) hr
    (((measurePreserving_add_left volume w).integrable_comp hf.aestronglyMeasurable).mpr hi)

theorem rescale_integral (hr : 0 < r) (w : Velocity) (f : Velocity → ℝ) :
    (∫ v, rescale w r f v) = ∫ v, f v :=
  (Packets.dilate_integral hr (fun z => f (w+z))).trans (integral_add_left_eq_self f w)

theorem rescale_density (hr : 0 < r) (hf : PositiveDensity f) (w : Velocity) :
    PositiveDensity (rescale w r f) :=
  ⟨fun _ => mul_pos (by positivity) (hf.pos _),(rescale_integral hr w f).trans hf.mass⟩

theorem rescale_distance (hr : 0 < r) (w : Velocity) (f g : Velocity → ℝ) :
    velocityL1 (rescale w r f) (rescale w r g) = velocityL1 f g := by
  rw [velocityL1,velocityL1,← rescale_integral hr w (fun v => |f v-g v|)]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  simp only [rescale]
  rw [← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < r^3)]

theorem rescale_thermal (hr : 0 < r) (w : Velocity) :
    rescale w r (thermal (r^2) w) = thermal 1 0 := by
  have he : thermalScale (r^2) = thermalScale 1 / r^3 := by
    unfold thermalScale
    rw [mul_one,Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast_mul hr.le,show ((2:ℕ):ℝ)*(3/2:ℝ) = (3:ℕ) by norm_num,
      Real.rpow_natCast,mul_inv]
    simp only [div_eq_mul_inv]
  funext v
  rw [rescale,thermal,affineVelocity,add_sub_cancel_left,thermal,sub_zero,he,
    bell,bell,norm_smul,Real.norm_of_nonneg hr.le,mul_pow,← mul_assoc,
    mul_div_cancel₀ _ (by positivity : r^3 ≠ 0)]
  congr 2
  field_simp

end LongTime

end FengWangKac.Boltzmann
