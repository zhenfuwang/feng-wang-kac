import FengWangKac.BoltzmannHSLsRadial

/-! # Continuity of pair products in the singular collision measure -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Viscosity
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory LongTime Appendix
open Sharp.Sobolev

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ} {e e' : Direction} {b₁ b₂ b' : Angular}
variable {ν₁ ν₂ D₁ D₂ l₁ l₂ : ℝ} {β₁ β₂ : ℝ → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ}
variable {q : ℝ → Velocity → ℝ} {γ' : ℝ}
variable {G J H : Velocity → Velocity} {Gs : ℕ → Velocity → Velocity}
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable {μ : Measure Ω} {μ' : Measure Ω'}
variable {V W : Ω → Velocity} {Vs Ws : ℕ → Ω → Velocity}
variable {𝒰 : Ultrafilter ℕ}

variable {φ : ℕ → ℕ} {ψ : Velocity → ℝ}


open Appendix.Regularized

variable {W₀ : Rate} {F F' : Event → ℝ} {X₀ : Spin}
variable {V₀ : Event} {M₀ : ℝ≥0∞}


namespace Modulus

def cost (γ B r D : ℝ) :=
  D + (r⁻¹ * (scale γ * D) + r * (scale γ * (B+B) + scale γ * B))

theorem cost_nonneg (hB : 0 ≤ B) (hr : 0 ≤ r) (hD : 0 ≤ D) :
    0 ≤ cost γ B r D := by
  have hh := scale_nonneg γ
  unfold cost
  positivity

theorem mixed (hγ : VerySoft γ) (hr : 0 < r) (hf : Expected volume f D)
    (hm : Measurable f) (hn : ∀ v, 0 ≤ f v) (hg : Density g)
    (h₁ : Expected volume (fun v => f v^3) (B+B))
    (h₂ : Expected volume (fun v => g v^3) B) :
    Expected volume (fun p => speed p ^ γ * product f g p) (cost γ B r D) := by
  have hi : Expected volume (product f g) D := by
    refine ⟨hf.integrable.mul_prod hg.integrable,?_⟩
    unfold product
    rw [Measure.volume_eq_prod,integral_prod_mul,hg.mass,mul_one]
    exact hf.le
  have hj := (local_left hγ hf).scale (inv_nonneg.mpr hr.le)
  have hk := ((local_left hγ h₁).add (local_right hγ h₂)).scale hr.le
  refine (hi.add (hj.add hk)).mono ((continuous_speed.measurable.pow_const _).mul
    ((hm.comp measurable_fst).mul (hg.measurable.comp measurable_snd))) (fun p => ?_)
    (fun p => radial_scalar hγ p (hn _) (hg.nonneg _) hr)
  exact mul_nonneg (Real.rpow_nonneg (speed_nonneg _) _) (mul_nonneg (hn _) (hg.nonneg _))

def gap (f g : Velocity → ℝ) (v : Velocity) := |f v - g v|

theorem gap_cube (hf : Density f) (hg : Density g)
    (h₁ : Expected volume (fun v => f v^3) B) (h₂ : Expected volume (fun v => g v^3) B) :
    Expected volume (fun v => gap f g v ^ 3) (B+B) := by
  refine (h₁.add h₂).mono ((hf.measurable.sub hg.measurable).abs.pow_const _)
    (fun _ => pow_nonneg (abs_nonneg _) _) (fun v => ?_)
  have hx := hf.nonneg v
  have hy := hg.nonneg v
  unfold gap
  rcases le_total (f v) (g v) with hl|hl
  · rw [abs_of_nonpos (sub_nonpos.mpr hl),neg_sub]
    exact (pow_le_pow_left₀ (sub_nonneg.mpr hl) (sub_le_self _ hx) _).trans
      (le_add_of_nonneg_left (by positivity))
  · rw [abs_of_nonneg (sub_nonneg.mpr hl)]
    exact (pow_le_pow_left₀ (sub_nonneg.mpr hl) (sub_le_self _ hy) _).trans
      (le_add_of_nonneg_right (by positivity))

theorem pair_change (hγ : VerySoft γ) (hr : 0 < r) (hf : Density f) (hg : Density g)
    (h₁ : Expected volume (fun v => f v^3) B) (h₂ : Expected volume (fun v => g v^3) B) :
    Expected volume (fun p => speed p ^ γ * |product f f p - product g g p|)
      (2 * cost γ B r (velocityL1 f g)) := by
  have hh : Expected volume (gap f g) (velocityL1 f g) :=
    ⟨(hf.integrable.sub hg.integrable).abs,le_rfl⟩
  have hm : Measurable (gap f g) := (hf.measurable.sub hg.measurable).abs
  have hn (v) : 0 ≤ gap f g v := abs_nonneg _
  have hi := mixed hγ hr hh hm hn hf (gap_cube hf hg h₁ h₂) h₁
  have hj := Fisher.Temporal.reverse (mixed hγ hr hh hm hn hg (gap_cube hf hg h₁ h₂) h₂)
  have hp (h : Density f) : Measurable (product f f) :=
    (h.measurable.comp measurable_fst).mul (h.measurable.comp measurable_snd)
  have hq : Measurable (product g g) :=
    (hg.measurable.comp measurable_fst).mul (hg.measurable.comp measurable_snd)
  rw [two_mul]
  refine (hi.add hj).mono ((continuous_speed.measurable.pow_const _).mul
    (((hp hf).sub hq).abs)) (fun p =>
      mul_nonneg (Real.rpow_nonneg (speed_nonneg _) _) (abs_nonneg _)) (fun p => ?_)
  rw [speed_swap,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (speed_nonneg _) _)
  have he : product f f p - product g g p =
      (f p.1-g p.1) * f p.2 + (f p.2-g p.2) * g p.1 := by unfold product;ring
  rw [he]
  exact (abs_add_le _ _).trans_eq (by
    rw [abs_mul,abs_mul,abs_of_nonneg (hf.nonneg _),abs_of_nonneg (hg.nonneg _)];rfl)

end Modulus

end Continuation.Viscosity
end FengWangKac.Boltzmann
