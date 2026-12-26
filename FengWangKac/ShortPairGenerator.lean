import FengWangKac.ShortPairBudget
import FengWangKac.ShortPairDivergence

/-!
# Generator estimate for the smoothed logarithmic test

The coefficient of the heat average of the squared score is arbitrarily
small. The cost is an inverse-square pair singularity with fourth moments,
divided by the heat time and the particle count. The constants are
independent of the numerical gradient and Hessian bounds of the datum.
-/

noncomputable section
open MeasureTheory Real Finset

namespace FengWangKac.ShortPair

variable {N : ℕ} {s c T G H : ℝ} {f : Velocity → ℝ}

/-- A locally integrable singular weight in dimension three. -/
def pairWeight (x z : Velocity) := ‖x-z‖⁻¹ ^ 2 * (bracket x ^ 4 + bracket z ^ 4)

def totalWeight (V : Configuration N) :=
  ∑ i, ∑ j ∈ Ioi i, pairWeight (V i) (V j)

theorem pairWeight_nonneg (x z : Velocity) : 0 ≤ pairWeight x z := by
  unfold pairWeight
  positivity

theorem totalWeight_nonneg (V : Configuration N) : 0 ≤ totalWeight V :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => pairWeight_nonneg _ _

def pairConstant (T c : ℝ) := 120 * (weightConstant T / (c / 240))

theorem pairConstant_pos (hT : 0 < T) (hc : 0 < c) : 0 < pairConstant T c := by
  have := weightConstant_pos hT
  unfold pairConstant
  positivity

private theorem test_pair (f : Velocity → ℝ) (s : ℝ) (V : Configuration N)
    {i j : Fin N} (hij : i ≠ j) :
    pairGenerator (test f s) V i j =
      velocityDivergence (field (gradient (potential f s)) (V j)) (V i) +
      velocityDivergence (field (gradient (potential f s)) (V i)) (V j) := by
  have he : particleDivergence (kacPairFlux (test f s) i j) j V =
      -particleDivergence (kacPairFlux (test f s) j i) j V := by
    rw [kacPairFlux_swap]
    simp [particleDivergence, particleGradient, gradient, sum_neg_distrib]
  rw [pairGenerator,he,sub_neg_eq_add]
  exact congrArg₂ (· + ·) (test_divergence _ _ hij) (test_divergence _ _ hij.symm)

theorem Data.pair_bound (h : Data f G) (hc : 0 < c) (hs : 0 < s) (ht : s ≤ T)
    (V : Configuration N) {i j : Fin N} (hij : i ≠ j) :
    |pairGenerator (test f s) V i j| ≤
      (c / 2) * (budget f s (V i) + budget f s (V j)) +
        pairConstant T c / s * pairWeight (V i) (V j) := by
  have hc' : 0 < c/240 := by positivity
  rw [test_pair _ _ _ hij]
  have hb (v w : Velocity) :
      |velocityDivergence (field (gradient (potential f s)) w) v| ≤
        60 * (charge f s T (c/240) ‖v-w‖⁻¹ v + charge f s T (c/240) ‖v-w‖⁻¹ w) := by
    by_cases hv : v = w
    · subst w
      rw [divergence_self,abs_zero]
      have := budget_nonneg f hs v
      have := weightConstant_pos (hs.trans_le ht)
      unfold charge
      positivity
    have hq : 0 < ‖v-w‖⁻¹ := inv_pos.mpr (norm_sub_pos_iff.mpr hv)
    exact divergence_le hv (h.charge_continuous hs) (charge_pos f hc' hs ht hq)
      (h.gradient_difference hc' hs ht hq.le)
  refine (abs_add_le _ _).trans ((add_le_add (hb (V i) (V j)) (hb (V j) (V i))).trans_eq ?_)
  rw [norm_sub_rev (V j) (V i)]
  unfold charge pairWeight pairConstant
  ring

private theorem sum_budget (b : Fin N → ℝ) (hb : ∀ i, 0 ≤ b i) :
    (∑ i, ∑ j ∈ Ioi i, (b i + b j)) ≤ 2 * N * ∑ i, b i := by
  have h (i) : (∑ j ∈ Ioi i, (b i + b j)) ≤ ∑ j, (b i + b j) :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => add_nonneg (hb i) (hb j)
  refine (sum_le_sum (s := univ) (fun i _ => h i)).trans_eq ?_
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum]
  ring

theorem Data.generator_bound (h : Data f G) (hn : 0 < N) (hc : 0 < c)
    (hs : 0 < s) (ht : s ≤ T) (V : Configuration N) :
    |kacGenerator (test f s) V| ≤
      c * (∑ i, budget f s (V i)) + pairConstant T c / s * totalWeight V / N := by
  have hn' : 0 < (N:ℝ) := by exact_mod_cast hn
  have hp : |∑ i, ∑ j ∈ Ioi i, pairGenerator (test f s) V i j| ≤
      ∑ i, ∑ j ∈ Ioi i, ((c / 2) * (budget f s (V i) + budget f s (V j)) +
        pairConstant T c / s * pairWeight (V i) (V j)) :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ =>
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj =>
        h.pair_bound hc hs ht V (mem_Ioi.mp hj).ne))
  simp only [sum_add_distrib, ← mul_sum] at hp
  have hu := sum_budget (fun i => budget f s (V i)) (fun _ => budget_nonneg f hs _)
  simp only [sum_add_distrib] at hu
  rw [kacGenerator,abs_div,Nat.abs_cast]
  refine (div_le_div_of_nonneg_right hp hn'.le).trans ?_
  refine (div_le_div_of_nonneg_right (add_le_add
    (mul_le_mul_of_nonneg_left hu (half_pos hc).le) le_rfl) hn'.le).trans_eq ?_
  unfold totalWeight
  field_simp

/-- Uniform short-time estimate for all smooth positive densities
satisfying the instantaneous bounds of Proposition 1.6. -/
theorem generator (c T : ℝ) (hc : 0 < c) (hT : 0 < T) :
    ∃ C > (0:ℝ), ∀ {N : ℕ}, 0 < N → ∀ {s : ℝ}, 0 < s → s ≤ T →
      ∀ {f : Velocity → ℝ} {G H : ℝ}, Differentiable ℝ (logDensity f) → FluxBounds f G H →
      ∀ V : Configuration N, -kacGenerator (test f s) V ≤
        c * (∑ i, budget f s (V i)) + C / s * totalWeight V / N := by
  refine ⟨_,pairConstant_pos hT hc,?_⟩
  intro N hn s hs ht f G H hf h V
  exact (neg_le_abs _).trans ((of_flux hf h).generator_bound hn hc hs ht V)

end FengWangKac.ShortPair
