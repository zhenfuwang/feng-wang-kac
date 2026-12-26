import FengWangKac.SharpTailBasic
import FengWangKac.LandauDerivativeBernsteinBounds
import FengWangKac.KacWeakUniqueness

/-!
# Gaussian comparison with constants uniform in the particle count

The same exponents work for the reference product and the full particle
law. Only continuity and a two-sided Gaussian profile are needed at the
initial time. In particular, the argument applies to smoothed products
without matching their energy to a specified value.
-/

noncomputable section
open MeasureTheory Real

namespace FengWangKac.Sharp

variable {N : ℕ} {l L t : ℝ} {f : Velocity → ℝ} {F : ℝ → Configuration N → ℝ}

def envelopeCost (l L : ℝ) := L + 1 + |log l| + |log L|

theorem envelopeCost_gt_one (l : ℝ) (hL : 0 < L) : 1 < envelopeCost l L := by
  unfold envelopeCost
  linarith only [hL,abs_nonneg (log l),abs_nonneg (log L)]

theorem tensor_envelope_bounds (hl : 0 < l) (hL : 0 < L) (hf : GaussianProfile l L f)
    (hc : Continuous f) (V : Configuration N) :
    exp (-envelopeCost l L * energy V) ≤ tensorDensity f V ∧
    tensorDensity f V ≤ exp (envelopeCost l L * N - min l 1 * energy V) := by
  let A := envelopeCost l L
  let a := min l 1
  have hA : 1 < A := envelopeCost_gt_one l hL
  have h₁ (v : Velocity) : exp (-A * bracket v ^ 2) ≤ f v := by
    refine le_trans ?_ (hf.pointwise_bounds hc v).1
    rw [← exp_log hl,← exp_add,exp_le_exp,bracket_sq]
    change -envelopeCost l L * (1 + ‖v‖ ^ 2) ≤ _
    have h₀ : L ≤ envelopeCost l L := by
      unfold envelopeCost
      linarith only [abs_nonneg (log l),abs_nonneg (log L)]
    have hlog : -log l ≤ envelopeCost l L := by
      unfold envelopeCost
      linarith only [neg_le_abs (log l),hL,abs_nonneg (log L)]
    linarith only [hlog,mul_le_mul_of_nonneg_right h₀ (sq_nonneg ‖v‖)]
  have h₂ (v : Velocity) : f v ≤ exp (A - a * bracket v ^ 2) := by
    refine (hf.pointwise_bounds hc v).2.trans ?_
    rw [← exp_log hL,← exp_add,exp_le_exp,bracket_sq]
    have hlog : log L + a ≤ A := by
      unfold A envelopeCost
      linarith only [le_abs_self (log L),hL,abs_nonneg (log l),show a ≤ 1 from min_le_right _ _]
    linarith only [hlog,mul_le_mul_of_nonneg_right (show a ≤ l from min_le_left _ _) (sq_nonneg ‖v‖)]
  constructor
  · rw [energy,Finset.mul_sum,exp_sum]
    exact Finset.prod_le_prod (fun i _ => (exp_pos _).le) (fun i _ => h₁ (V i))
  · refine (Finset.prod_le_prod (fun i _ => (hf.pos (V i)).le)
      (fun i _ => h₂ (V i))).trans_eq ?_
    rw [← exp_sum,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,← Finset.mul_sum,mul_comm (N : ℝ)]
    rfl

theorem product_envelope (hl : 0 < l) (hL : 0 < L) (hf : GaussianProfile l L f)
    (hc : Continuous f) (N : ℕ) :
    PowerEnvelope (min l 1) (envelopeCost l L) (tensorDensity (N := N) f) :=
  ⟨tensorDensity_mass_one hf.mass,ae_of_all _ (tensor_envelope_bounds hl hL hf hc)⟩

theorem solution_envelope (hl : 0 < l) (hL : 0 < L) (hf : GaussianProfile l L f)
    (hc : Continuous f) (hn : 0 < N) (hF : IsWeakKacSolution F)
    (hi : F 0 =ᵐ[volume] tensorDensity f) (ht : 0 ≤ t) :
    PowerEnvelope (min l 1) (envelopeCost l L) (F t) := by
  let A := envelopeCost l L
  let a := min l 1
  have hA : 1 < A := envelopeCost_gt_one l hL
  have hA' := zero_lt_one.trans hA
  have ha : 0 < a := lt_min hl zero_lt_one
  have hn' : 0 < (N : ℝ) := by positivity
  let p := fun x : ℝ => exp (-A * x)
  let q := fun x : ℝ => exp (A * N - a * x)
  have hp : Integrable (p ∘ energy (N := N)) := by
    simpa only [p,Function.comp_def,one_mul] using
      Integrable.of_integral_ne_zero (particle_gaussian_mass_pos (N := N) zero_lt_one hA').ne'
  have hq : Integrable (q ∘ energy (N := N)) := by
    simp only [q,Function.comp_def,sub_eq_add_neg,exp_add,← neg_mul]
    exact Integrable.of_integral_ne_zero
      (particle_gaussian_mass_pos (N := N) (exp_pos (A * N)) ha).ne'
  have ho (x : ℝ) (hx : 0 ≤ x) : p x < q x := by
    apply exp_lt_exp.mpr
    linarith only [mul_pos hA' hn',mul_le_mul_of_nonneg_right
      (show a ≤ A from (min_le_right _ _).trans hA.le) hx]
  have hg : Continuous (tensorDensity (N := N) f) :=
    continuous_finset_prod _ fun i _ => hc.comp (continuous_apply i)
  obtain ⟨G,hG,h₀,hb⟩ := weak_solution_between_radial (p := p) (q := q)
    (by unfold p; fun_prop) (by unfold q; fun_prop) hp hq (fun _ _ => exp_pos _) ho hg
    (tensorDensity_mass_one hf.mass) (tensor_envelope_bounds hl hL hf hc)
  have he : KacEnvelope G := by
    refine ⟨exp (A * N),exp_pos _,a,ha,A,hA',1,zero_lt_one,fun s _ => ?_⟩
    simpa only [p,q,sub_eq_add_neg,exp_add,← neg_mul,one_mul] using hb s
  have heq := unique_of_reciprocal_contraction (fun _ h => h.reciprocal_contraction hn)
    hF hG he.energy_bounded (hi.trans (Filter.EventuallyEq.of_eq h₀.symm)) t ht
  refine ⟨hF.mass _ ht,?_⟩
  filter_upwards [heq,hb t] with V hV h
  rw [hV]
  exact h

end FengWangKac.Sharp
