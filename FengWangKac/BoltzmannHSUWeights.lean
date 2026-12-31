import FengWangKac.BoltzmannHSUCaps
import FengWangKac.BoltzmannHSEStrip

/-! # Submultiplicative polynomial approximations to the Gaussian weight -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann.HSU
open HardRelaxation

variable {f g : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {C c a A B E T t s x y z d δ ε K D L M R r η : ℝ} {n : ℕ}
variable {v w : Velocity} {p : Pair} {σ e : Direction}

/-- The exponent is also the polynomial degree. This choice ensures a uniform
angular gain at large energy without testing against an unbounded exponential. -/
def poly (n : ℕ) (x : ℝ) := (1 + x / n) ^ n

theorem poly_pos (n : ℕ) (hx : 0 ≤ x) : 0 < poly n x := by
  unfold poly
  positivity

theorem poly_meas (n : ℕ) : Measurable (poly n) := by
  unfold poly
  fun_prop

theorem poly_limit (x : ℝ) : Tendsto (fun n => poly n x) atTop (𝓝 (exp x)) :=
  Real.tendsto_one_add_div_pow_exp x

theorem poly_exp (n : ℕ) (hx : 0 ≤ x) : poly n x ≤ exp x := by
  rcases eq_or_ne n 0 with rfl|hn
  · simpa [poly] using Real.one_le_exp hx
  have hp : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  calc
    _ ≤ exp (x/n) ^ n := pow_le_pow_left₀ (by positivity)
      ((add_comm (1:ℝ) (x/n)).le.trans (add_one_le_exp _)) _
    _ = _ := by rw [← exp_nat_mul,mul_div_cancel₀ _ hp]

theorem poly_mono (n : ℕ) (hx : 0 ≤ x) (h : x ≤ y) : poly n x ≤ poly n y :=
  pow_le_pow_left₀ (by positivity)
    (add_le_add le_rfl (div_le_div_of_nonneg_right h (by positivity))) _

theorem poly_mul (n : ℕ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    poly n (x+y) ≤ poly n x * poly n y := by
  unfold poly
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [add_div]
  linarith only [show 0 ≤ x / n * (y / n) by positivity]

theorem poly_small (hn : K ≤ n) (hK : 0 < K) (hd : d ∈ Ioc (0:ℝ) 1)
    (hy : K ≤ y) (hx : 0 ≤ x) (h : x ≤ (1-d)*y) :
    poly n x * (d*K/2) ≤ poly n y := by
  have h₀ := hK.trans_le hn
  have hy₀ := hK.trans_le hy
  have h₁ : 0 ≤ y - x := by nlinarith [mul_nonneg hd.1.le hy₀.le]
  have h₂ : d*K/2 ≤ 1 + (n:ℝ) * ((y-x)/(n+x)) := by
    apply le_trans _ (le_add_of_nonneg_left zero_le_one)
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    have hxy := le_of_sub_nonneg h₁
    have h₃ : K*((n:ℝ)+x) ≤ 2*n*y := by
      linarith only [mul_le_mul_of_nonneg_left hy h₀.le,
        mul_le_mul hn hxy hx h₀.le]
    have h₄ : d*y ≤ y-x := by linarith
    linarith only [mul_le_mul_of_nonneg_left h₃ hd.1.le,
      mul_le_mul_of_nonneg_left h₄ h₀.le]
  refine (mul_le_mul_of_nonneg_left
    (h₂.trans (one_add_mul_le_pow ((show (-2:ℝ) ≤ 0 by norm_num).trans (by positivity : 0 ≤ (y-x)/(n+x))) n))
    (poly_pos n hx).le).trans_eq ?_
  unfold poly
  rw [← mul_pow]
  congr 1
  field_simp
  ring

def load (n : ℕ) (a : ℝ) (v : Velocity) : ℝ := poly n (a*‖v‖^2)

theorem load_pos (n : ℕ) (ha : 0 ≤ a) (v : Velocity) : 0 < load n a v :=
  poly_pos n (by positivity)

theorem load_meas (n : ℕ) (a : ℝ) : Measurable (load n a) :=
  (poly_meas n).comp (by fun_prop : Measurable (fun v : Velocity => a*‖v‖^2))

theorem load_exp (n : ℕ) (ha : 0 ≤ a) (v : Velocity) :
    load n a v ≤ exp (a*‖v‖^2) :=
  poly_exp n (by positivity)

theorem load_dominated (n : ℕ) (ha : 0 ≤ a) (hd : 0 < d) (v : Velocity) :
    load n a v ≤ (1+a/d)^n * exp (d*‖v‖^2) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (load_exp n hd.le v) (by positivity))
  unfold load poly
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  have h : a*‖v‖^2 / n = a/d * (d * ‖v‖^2 / n) := by
    rw [← mul_div_assoc,← mul_assoc,div_mul_cancel₀ a hd.ne']
  rw [h]
  linarith only [show 0 ≤ a/d by positivity,show 0 ≤ d*‖v‖^2 / n by positivity]

theorem load_bell (n : ℕ) (ha : 0 ≤ a) (hc : 0 ≤ C) (hd : 0 < d) (v : Velocity) :
    load n a v * bell C d v ≤ bell ((1+a/(d/2))^n * C) (d/2) v := by
  have he := mul_le_mul_of_nonneg_right (load_dominated n ha (half_pos hd) v)
    (show 0 ≤ bell C d v by unfold bell; positivity)
  refine he.trans_eq ?_
  unfold bell
  rw [mul_mul_mul_comm,← exp_add]
  congr 2
  ring

theorem load_transfer (n : ℕ) (ha : 0 ≤ a) (p : Pair) (σ : Direction) :
    load n a p.1 ≤ load n a (outgoing p σ).1 * load n a (outgoing p σ).2 := by
  refine (poly_mono n (by positivity : 0 ≤ a * ‖p.1‖^2)
    (mul_le_mul_of_nonneg_left (show ‖p.1‖^2 ≤ energy p from
      le_add_of_nonneg_right (sq_nonneg _)) ha)).trans ?_
  rw [← energy_outgoing p σ,energy,mul_add]
  exact poly_mul n (by positivity) (by positivity)

end FengWangKac.Boltzmann.HSU
