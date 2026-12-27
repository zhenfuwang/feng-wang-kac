import FengWangKac.SharpDifferenceWeight

/-! # Pointwise bounds with an arbitrarily small density exponent -/

noncomputable section
open MeasureTheory Real Finset Metric
open scoped ContDiff InnerProductSpace
namespace FengWangKac.Sharp.Difference
open Higher HigherBernstein Bernstein Common

variable {l L G H c Q A B C h η : ℝ} {q m n : ℕ}
  {u s f g : Velocity → ℝ} {φ : Velocity → Velocity} {v w z : Velocity}

variable {j k : ℕ} {U V : Sample l L G H c Q → Velocity → ℝ}

theorem Jet.pointwise (hu : Jet j U) (hl : 0 < l) (hL : 0 < L) (hc : 0 < c)
    (hQ : 0 < Q) (hq : 0 < q) :
    ∃ C ≥ (1:ℝ), ∀ (x : Sample l L G H c Q) (X : ℝ), 1 ≤ X → x.now.h⁻¹ ≤ X^q →
      ∀ v, root x.sum q v * (x.now.h^j * |U x v|) ≤ C * X := by
  obtain ⟨C,hC,ha⟩ := (hu.power hq).sup hl hL hc hQ
  refine ⟨1+C,by linarith,fun x X hX hx v => ?_⟩
  have hp := x.now.small
  have hr := root_pos x.sum q v
  have hb := ha x v
  rw [weighted,abs_mul,abs_of_pos (root_pos _ _ _),abs_mul,abs_of_pos (pow_pos hp _),
    abs_pow,pow_succ,pow_mul] at hb
  have hX' := zero_lt_one.trans_le hX
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) hq.ne').mp
  rw [mul_pow,mul_pow,mul_pow,root_pow _ hq]
  refine le_trans (b := C * x.now.h⁻¹) ?_ (mul_le_mul ?_ hx (by positivity) (by positivity))
  · rw [← div_eq_mul_inv,le_div_iff₀ hp]
    exact (by ring : root x.sum 1 v * ((x.now.h ^ j) ^ q * |U x v| ^ q) * x.now.h =
      root x.sum 1 v * ((x.now.h ^ j) ^ q * x.now.h * |U x v| ^ q)).trans_le hb
  exact (le_add_of_nonneg_left zero_le_one).trans (le_self_pow₀ (by linarith) hq.ne')

theorem log_jet (hl : 0 < l) (hL : 0 < L) (G H : ℝ) (hc : 0 < c)
    (hQ : 0 < Q) (i : Fin 3) :
    Jet 1 (fun x : Sample l L G H c Q => partialD [i] (logDensity x.sum)) := by
  refine ⟨fun x => ?_,Sample.logarithm hl hL G H hc hQ [i] (by simp),fun k => ?_⟩
  · exact HigherBernstein.smooth (x.sum_smooth.log fun v => (x.positive v).ne') _
  exact Sample.logarithm hl hL G H hc hQ [k,i] (by simp)

end FengWangKac.Sharp.Difference
