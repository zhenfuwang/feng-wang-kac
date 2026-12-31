import FengWangKac.BoltzmannHSUaaRadial

/-! # First angular variation of a pair of square roots -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology InnerProductSpace

namespace FengWangKac.Boltzmann.Continuation.Viscosity.TimeScore
open Fisher Fisher.Temporal JointEntropyPair Sharp Sums Appendix LongTime
open Appendix.ClassicalUpgrade

variable {c C a A L B K M R U T t s d δ ε τ γ l D ν₀ κ η ρ θ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n m r k j : ℕ} {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {W W' : Rate} {V : Configuration n} {F G : Configuration n → ℝ}
variable {p : Pair} {x : Event} {Z : ℝ → ℝ}
variable {I J : ℝ} {X : Spin}
theorem action_continuous (hf : LogSlice f c C a A L) : Continuous (actionDensity f) := by
  have he : Continuous (energyDensity (amplitude f)) :=
    ((amplitude_c1 hf).continuous_fderiv le_rfl).norm.pow _
  have hl : Continuous (leg (energyDensity (amplitude f)) f) :=
    ((continuous_speed.mul (he.comp continuous_fst)).mul (hf.continuous.comp continuous_snd))
  exact hl.add (hl.comp continuous_swap)

theorem price_continuous (hf : LogSlice f c C a A L) (g : Velocity → ℝ) (z : Spin × Velocity) :
    Continuous (fun s => price f g s z) := by
  refine continuous_const.add ((action_continuous hf).comp ?_)
  change Continuous (fun s => orbit s z)
  unfold orbit
  fun_prop

theorem root_sq (hf : PositiveDensity f) (v : Velocity) : amplitude f v ^ 2 = f v :=
  Real.sq_sqrt (hf.pos v).le

theorem root_nonneg (f : Velocity → ℝ) (v : Velocity) : 0 ≤ amplitude f v :=
  Real.sqrt_nonneg _

theorem mixed_bound {a b d e q r : ℝ} (hr : 0 ≤ r) :
    (b*r*e + d*r*a) * q ≤ r * q^2 + (r * b^2 * e^2 + r * d^2 * a^2) := by
  have he : (b*e + d*a)*q ≤ q^2 + (b^2 * e^2 + d^2 * a^2) := by
    nlinarith only [sq_nonneg (b*e-q),sq_nonneg (d*a-q),sq_nonneg (b*e),sq_nonneg (d*a)]
  linarith only [mul_le_mul_of_nonneg_left he hr]

theorem root_bound (hf : LogSlice f c C a A L) (v w y : Velocity)
    (hy : ‖y‖ ≤ speed (v,w)) (q : ℝ) (hq : 0 ≤ q) :
    ‖(fderiv ℝ (amplitude f) v y * amplitude f w +
        amplitude f v * fderiv ℝ (amplitude f) w (-y)) * q‖ ≤
      speed (v,w) * q^2 + actionDensity f (v,w) := by
  have h₁ := ((fderiv ℝ (amplitude f) v).le_opNorm y).trans
    (mul_le_mul_of_nonneg_left hy (norm_nonneg _))
  have hy' : ‖-y‖ ≤ speed (v,w) := by rw [norm_neg]; exact hy
  have h₂ := ((fderiv ℝ (amplitude f) w).le_opNorm (-y)).trans
    (mul_le_mul_of_nonneg_left hy' (norm_nonneg _))
  rw [norm_mul,Real.norm_of_nonneg hq]
  refine (mul_le_mul_of_nonneg_right (norm_add_le _ _) hq).trans ?_
  rw [norm_mul,norm_mul,Real.norm_of_nonneg (root_nonneg f v),
    Real.norm_of_nonneg (root_nonneg f w),mul_comm (amplitude f v)]
  refine (mul_le_mul_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_right h₁ (root_nonneg f w))
      (mul_le_mul_of_nonneg_right h₂ (root_nonneg f v))) hq).trans ?_
  refine (mixed_bound (speed_nonneg _)).trans_eq ?_
  simp only [root_sq hf.density,actionDensity,leg,energyDensity,speed_swap,Prod.fst_swap,
    Prod.snd_swap]

def rootPair (f : Velocity → ℝ) (p : Pair) := amplitude f p.1 * amplitude f p.2

def factorAt (f g : Velocity → ℝ) (z : Spin × Velocity) :=
  g z.2 * amplitude f (partner z.2 z.1)

theorem arc_bound (hf : LogSlice f c C a A L) (hg : ∀ v, 0 ≤ g v)
    (z : Spin × Velocity) (r : ℝ) :
    ∃ d, HasDerivAt (fun s => rootPair f (orbit s z) * factorAt f g z) d r ∧
      ‖d‖ ≤ price f g r z := by
  have hd := (amplitude_c1 hf).differentiable le_rfl
  have hk := kick_derivative z.1 r
  have hv := (hd (z.2+kick r z.1)).hasFDerivAt.comp_hasDerivAt r (hk.const_add z.2)
  have hw := (hd (partner z.2 z.1 - kick r z.1)).hasFDerivAt.comp_hasDerivAt r
    (hk.const_sub (partner z.2 z.1))
  refine ⟨_,(hv.mul hw).mul_const (factorAt f g z),?_⟩
  have hy : ‖(2:ℝ)⁻¹ • spoke z.1 (r+π/2)‖ ≤ speed (orbit r z) := by
    rw [orbit_speed,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : 0 < (2:ℝ)⁻¹),
      spoke_norm]
    linarith only [abs_nonneg z.1.1]
  have hp := root_bound hf (orbit r z).1 (orbit r z).2 _ hy (factorAt f g z)
    (mul_nonneg (hg _) (root_nonneg _ _))
  refine hp.trans_eq ?_
  rw [price,leg,orbit_speed,orbit_speed,orbit_zero,factorAt,mul_pow,root_sq hf.density,mul_assoc]

def angularEffort (s : ℝ) (f g : Velocity → ℝ) (z : Spin × Velocity) :=
  |rootPair f (orbit s z) - rootPair f (orbit 0 z)| * factorAt f g z

theorem arc_cost (hf : LogSlice f c C a A L) (hg : ∀ v, 0 ≤ g v)
    (z : Spin × Velocity) (s : ℝ) :
    angularEffort s f g z ≤ ∫ r in uIoc 0 s, price f g r z := by
  have ht := fundamental (price_continuous hf g z) (arc_bound hf hg z) s
  rw [← sub_mul,abs_mul,abs_of_nonneg (show 0 ≤ factorAt f g z from
    mul_nonneg (hg _) (root_nonneg _ _))] at ht
  exact ht

end FengWangKac.Boltzmann.Continuation.Viscosity.TimeScore
