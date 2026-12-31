import FengWangKac.BoltzmannHSLkShape

/-! # Convexity and local curvature control of the damped energy -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Uniform
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ}


def logarithmic (n : ℕ) (s x : ℝ) :=
  ((n : ℝ) + 10) / x - 4 * x / (x ^ 2 + s)

def factor (n : ℕ) (r : ℝ) :=
  ((n : ℝ) + 10) * ((n : ℝ) + 9) -
    (8 * ((n : ℝ) + 10) + 4) * r + 24 * r ^ 2

def size (n : ℕ) := ((n : ℝ) + 10) * ((n : ℝ) + 9) + 24

theorem size_pos (n : ℕ) : 0 < size n := by unfold size; positivity

theorem factor_range (hr : r ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    factor n r ∈ Icc 0 (size n) := by
  have h₁ : 0 ≤ 8 * ((n : ℝ) + 10) + 4 := by positivity
  unfold factor size
  constructor
  · nlinarith [hr.2, Nat.cast_nonneg (α := ℝ) n,
      mul_le_of_le_one_right h₁ hr.2]
  · nlinarith [mul_nonneg h₁ hr.1, pow_le_pow_left₀ hr.1 hr.2 2]

theorem shape_has (hs : 0 ≤ s) (hx : 0 < x) (n : ℕ) :
    HasDerivAt (shape n s) (shape n s x * logarithmic n s x) x := by
  have h := hasDerivAt_id' x
  have hq := (((h.fun_pow 2).fun_add (hasDerivAt_const x s)).fun_pow 2)
  convert (h.fun_pow (n + 10)).fun_div hq (by positivity) using 1
  norm_num [shape, logarithmic, show n + 10 - 1 = n + 9 by omega]
  field_simp
  ring

theorem shape_second (hs : 0 ≤ s) (hx : 0 < x) (n : ℕ) :
    HasDerivAt (deriv (shape n s))
      (shape n s x / x ^ 2 * factor n (x ^ 2 / (x ^ 2 + s))) x := by
  have he : deriv (shape n s) =ᶠ[𝓝 x] fun y => shape n s y * logarithmic n s y := by
    filter_upwards [isOpen_Ioi.eventually_mem hx] with y hy using (shape_has hs hy n).deriv
  have hi := hasDerivAt_id' x
  have h₁ := (hasDerivAt_const x ((n : ℝ) + 10)).fun_div hi hx.ne'
  have h₂ := ((hasDerivAt_const x 4).fun_mul hi).fun_div
    ((hi.fun_pow 2).fun_add (hasDerivAt_const x s)) (by positivity)
  apply HasDerivAt.congr_of_eventuallyEq _ he
  convert (shape_has hs hx n).fun_mul (h₁.fun_sub h₂) using 1
  norm_num [logarithmic, factor]
  field_simp
  ring

theorem energy_ratio (hs : 0 ≤ s) (hx : 0 < x) : x ^ 2 / (x ^ 2 + s) ∈ Icc (0 : ℝ) 1 :=
  ⟨by positivity, (div_le_one (by positivity)).mpr (le_add_of_nonneg_right hs)⟩

theorem shape_convex (hs : 0 ≤ s) (n : ℕ) : ConvexOn ℝ (Ioi 0) (shape n s) := by
  refine convexOn_of_deriv2_nonneg' (convex_Ioi _) (fun _ hx =>
    (shape_has hs hx n).differentiableAt.differentiableWithinAt)
    (fun _ hx => (shape_second hs hx n).differentiableAt.differentiableWithinAt) ?_
  intro x hx
  change 0 ≤ deriv (deriv (shape n s)) x
  rw [(shape_second hs hx n).deriv]
  exact mul_nonneg (div_nonneg (shape_pos hs hx n).le (sq_nonneg x))
    (factor_range (energy_ratio hs hx) n).1

def bound (n : ℕ) := 2 ^ (n + 10) * size n

theorem bound_pos (n : ℕ) : 0 < bound n := by
  have := size_pos n
  unfold bound
  positivity

theorem shape_curvature (hs : 0 ≤ s) (hx : 0 < x) (hz : z ∈ Ioc 0 (2 * x)) (n : ℕ) :
    deriv (deriv (shape n s)) z ≤ bound n * shape n s x / x ^ 2 := by
  have hz' := hz.1
  have h₁ := shape_ratio (n := n) hs (by positivity : 0 < 2 * x)
    hz' hz.2 (by omega : 2 ≤ n + 6)
  have h₂ : shape n s z / z ^ 2 ≤ 2 ^ (n + 10) * shape n s x / x ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [h₁, mul_le_mul_of_nonneg_right (shape_double hs hx n) (sq_nonneg z),
      mul_nonneg (shape_pos hs hz' n).le (sq_nonneg x)]
  rw [(shape_second hs hz' n).deriv]
  have hf := factor_range (energy_ratio hs hz') n
  exact (mul_le_mul h₂ hf.2 hf.1
    (by have := shape_pos hs hx n; positivity)).trans_eq (by unfold bound; ring)

end Continuation.Uniform
end FengWangKac.Boltzmann
