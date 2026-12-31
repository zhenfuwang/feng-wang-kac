import FengWangKac.BoltzmannHSUabAngular
import FengWangKac.BoltzmannHSEkDualCollision

/-! # Velocity testing without angular cancellation -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology InnerProductSpace

namespace FengWangKac.Boltzmann.Continuation.Viscosity.FluxSpace
open Fisher Fisher.Temporal JointEntropyPair Sharp Sums Appendix LongTime
open Appendix.ClassicalUpgrade

variable {c C a A L B K M R U T t s d δ ε τ γ l D ν₀ κ η ρ θ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n m r k j : ℕ} {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {W : Rate} {I α Q₀ q p x y z F G r₀ : ℝ}
variable {X : Spin}
variable {P : Spin × Velocity → ℝ}
open Fisher.Temporal.Dual

theorem mass_scalar (hγ : VerySoft γ) (hr : 0 ≤ r₀) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (hF : x+x^3 ≤ F) (hG : y+y^3 ≤ G) :
    r₀ * (x*y)*z^2 ≤ (if r₀ < 1 then 1 else 0)*(F+G+z^3) +
      r₀^(-γ)*((F+z^3)*G) := by
  have hFn : 0 ≤ F := (by positivity : 0 ≤ x+x^3).trans hF
  have hGn : 0 ≤ G := (by positivity : 0 ≤ y+y^3).trans hG
  have hz' := Fisher.Temporal.Dual.pair (pow_nonneg hz 3) hx
    (show (z^2)^3 ≤ (z^3)^2 from le_of_eq (by ring))
  have hp : x*z^2 ≤ F+z^3 := by linarith
  rcases hr.eq_or_lt with he|hr
  · rw [← he,zero_mul,zero_mul,if_pos zero_lt_one]
    positivity
  have hh : r₀*y ≤ (if r₀ < 1 then 1 else 0) + r₀^(-γ)*G := by
    split_ifs with hu
    · exact (near_linear hγ hr hu hy).trans (by gcongr; linarith)
    have h : r₀ ≤ r₀^(-γ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le (le_of_not_gt hu)
        (show (1:ℝ) ≤ -γ by linarith [hγ.2])
    rw [zero_add]
    exact mul_le_mul h (by linarith [pow_nonneg hy 3]) hy (by positivity)
  have he := mul_le_mul hp hh (by positivity) (by positivity)
  have hh' : 0 ≤ (if r₀ < 1 then 1 else 0) * G := by split <;> simp [hGn]
  linarith only [he,hh']

theorem mass_pair (hf : LogSlice f c C a A L) (hγ : VerySoft γ)
    (hB : Expected volume (fun v => f v^3) B) (hi : information f ≤ I)
    (hg : Admissible g) (hs : |s| ≤ π/2) :
    Expected ((spinLaw γ).prod volume) (fun p => |p.1.1| *
      (f (p.2 + kick s p.1) * f (partner p.2 p.1 - kick s p.1)) * g p.2 ^ 2)
      (unitCost γ B I) := by
  have hh := control hf hB hi
  have hh₁ := local_integral hh hg.ctl hγ s
  have hh₂ := (Fisher.Temporal.Dual.outgoing hh hγ s).add (Fisher.Temporal.Dual.incoming hh hg.ctl hγ hs)
  have hc := hf.continuous
  refine (hh₁.add hh₂).mono (by have := hg.meas; fun_prop)
    (fun p => mul_nonneg (mul_nonneg (abs_nonneg _) (mul_nonneg
      (hf.density.pos _).le (hf.density.pos _).le)) (sq_nonneg _)) ?_ |>.trans ?_
  · rintro ⟨X,v⟩
    have h (w : Velocity) : f w+f w^3 ≤ Fisher.Temporal.Dual.major f w :=
      (le_add_of_nonneg_right (slope_nonneg f w)).trans (major_bound hf w)
    refine (mass_scalar hγ (abs_nonneg X.1) (hf.density.pos _).le
      (hf.density.pos _).le (hg.nn v) (h _) (h _)).trans_eq ?_
    simp only [trigger, undo]
    ring
  have hM := hh.nonneg
  have hL : 0 ≤ localMass γ := integral_nonneg (localPower_nonneg _)
  unfold unitCost
  dsimp only
  exact le_mul_of_one_le_left (by positivity) (by norm_num)

theorem mass_variation (hf : LogSlice f c C a A L) (hγ : VerySoft γ)
    (hB : Expected volume (fun v => f v^3) B) (hi : information f ≤ I)
    (hg : Admissible g) (hs : |s| ≤ π/2) :
    Expected ((spinLaw γ).prod volume) (fun p =>
      |p.1.1| * |Decay.spinChange f p.2 s p.1| * g p.2 ^ 2)
      (2 * unitCost γ B I) := by
  have h₁ := mass_pair hf hγ hB hi hg hs
  have h₂ := mass_pair hf hγ hB hi hg (show |(0 : ℝ)| ≤ π/2 by rw [abs_zero]; positivity)
  rw [two_mul]
  refine (h₁.add h₂).mono ((measurable_fst.fst.abs.mul
    (change_continuous hf continuous_snd continuous_const continuous_fst).abs.measurable).mul
      ((hg.meas.comp measurable_snd).pow_const _)) (fun _ => by positivity) (fun x => ?_)
  have he (x : Spin) : kick 0 x = 0 := by simp [kick]
  simp only [Decay.spinChange, he, add_zero, sub_zero, ← add_mul, ← mul_add]
  gcongr
  have hm (v w : Velocity) : 0 ≤ f v * f w := mul_nonneg (hf.density.pos v).le (hf.density.pos w).le
  exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (hm _ _),abs_of_nonneg (hm _ _)])

end FengWangKac.Boltzmann.Continuation.Viscosity.FluxSpace
