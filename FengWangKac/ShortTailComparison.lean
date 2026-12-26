import FengWangKac.KacWeakUniqueness

/-!
# Exact propagation of the initial Gaussian majorant

The upper bound retains its original exponent and prefactor. A smaller
positive lower comparator permits the radial construction, but the
lower comparator does not appear in the estimate.
-/

noncomputable section
open MeasureTheory Real
open scoped ContDiff

namespace FengWangKac

variable {N : ℕ} {a : InitialBounds} {f : Velocity → ℝ}
  {F : ℝ → Configuration N → ℝ}

namespace ShortTail

def upper (L : ℝ) (v : Velocity) := L * exp (-L⁻¹ * ‖v‖^2)

theorem upper_pos {L : ℝ} (hL : 0 < L) (v : Velocity) : 0 < upper L v :=
  mul_pos hL (exp_pos _)

end ShortTail

theorem IsWeakKacSolution.product_upper (hF : IsWeakKacSolution F) (hn : 0 < N)
    (hf : InitialDensity a f) (hi : F 0 =ᵐ[volume] tensorDensity f) (t : ℝ) (ht : 0 ≤ t) :
    ∀ᵐ V ∂volume, F t V ≤ tensorDensity (ShortTail.upper a.L₀) V := by
  obtain ⟨_,_,_,_,D,hD,d,hd,_,hb⟩ := hf.radial_sandwich N
  let c := a.L₀⁻¹
  let C := a.L₀ ^ N * exp (c * N)
  let b := min (C/2) d
  have hc : 0 < c := inv_pos.mpr a.gaussian_pos
  have hC : 0 < C := mul_pos (pow_pos a.gaussian_pos _) (exp_pos _)
  have hb' : 0 < b := lt_min (half_pos hC) hd
  have hlt (x : ℝ) (hx : 0 ≤ x) :
      b * exp (-(D+c)*x) < C * exp (-c*x) :=
    (mul_lt_mul_of_pos_right ((min_le_left _ d).trans_lt (half_lt_self hC)) (exp_pos _)).trans_le
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (neg_le_neg (le_add_of_nonneg_left hD.le)) hx)) hC.le)
  have hg : Continuous (tensorDensity (N := N) f) := by
    unfold tensorDensity
    exact continuous_finset_prod _ fun i _ => hf.continuous.comp (continuous_apply i)
  have hs (V : Configuration N) : b * exp (-(D+c)*energy V) ≤ tensorDensity f V ∧
      tensorDensity f V ≤ C * exp (-c*energy V) := by
    constructor
    · refine le_trans ?_ (hb V).1
      exact mul_le_mul (min_le_right _ _) (exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg (le_add_of_nonneg_right hc.le))
          ((Nat.cast_nonneg N).trans (energy_ge_count V)))) (exp_pos _).le hd.le
    · unfold C
      rw [← tensor_gaussian]
      refine Finset.prod_le_prod (fun i _ => (hf.pos (V i)).le) (fun i _ => ?_)
      dsimp only [c]
      rw [neg_mul,← div_eq_inv_mul,← neg_div]
      exact hf.gaussian _
  obtain ⟨G,hG,h₀,he⟩ := weak_solution_between_radial
    (p := fun x => b * exp (-(D+c)*x)) (q := fun x => C * exp (-c*x))
    (by fun_prop) (by fun_prop)
    (Integrable.of_integral_ne_zero (particle_gaussian_mass_pos hb' (add_pos hD hc)).ne')
    (Integrable.of_integral_ne_zero (particle_gaussian_mass_pos hC hc).ne')
    (fun _ _ => mul_pos hb' (exp_pos _)) hlt hg (tensorDensity_mass_one hf.mass) hs
  filter_upwards [he t,hF.unique_product hn hf hi hG (hi.trans
    (Filter.EventuallyEq.of_eq h₀.symm)) t ht] with V hv h
  rw [h]
  exact hv.2.trans_eq (tensor_gaussian a.L₀ c V).symm

end FengWangKac
