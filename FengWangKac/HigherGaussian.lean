import FengWangKac.HigherSum
import FengWangKac.HigherEntries
import FengWangKac.LandauDerivativeBernsteinBounds
import FengWangKac.LandauSecond

/-!
# Lemma 2.8 at order two for the Landau equation

All constants in the inequality are fixed by the Gaussian profile and
the logarithmic gradient estimate. In particular there is no input bound
on the Hessian. The coefficient derivatives are obtained by polarization
from the convolved quadratic form.
-/

noncomputable section
open Real Set
open scoped ContDiff

namespace FengWangKac
open Bernstein Higher

variable {l L G : ℝ}

/-- The estimates needed for the second-order commutator on each slice. -/
theorem higher_bounds_of_gaussian (hl : 0 < l) (hL : 0 < L) (hG : 0 ≤ G) :
    ∃ A > (0 : ℝ), ∃ B > (0 : ℝ), ∃ c > (0 : ℝ),
      ∀ (f : Velocity → ℝ) (σ : Velocity → DiffusionFrame),
      Differentiable ℝ f → GaussianProfile l L f →
      (∀ v, ‖logGradient f v‖ ≤ G * bracket v) →
      (∀ v p, frameQuadratic (σ v) p = landauQuadratic f v p) →
      HigherBounds A B G c f σ := by
  obtain ⟨_, _, c, hc, ha⟩ := landau_anisotropic_of_gaussian hL hl
  obtain ⟨C₁,h₁,hd⟩ := landau_derivative_upper L l hL hl
  obtain ⟨C₂,h₂,hd'⟩ := landau_second_derivative hL hl hG
  let A := max (3 * C₁) (3 * C₂)
  let B := L * (exp (l / 2) / (l / 2)) ^ 2
  have hA : 0 < A := by unfold A; positivity
  have hB : 0 < B := by unfold B; positivity
  refine ⟨A,hA,B,hB,c,hc,?_⟩
  intro f σ hf hg hs hσ
  have hq := ha f (fun v => (hg.pos v).le) hg.mass hg.upper
  have h₃ := hd f hf.continuous.aestronglyMeasurable (fun v => (hg.pos v).le) hg.upper
  have h₄ := hd' f hf hg.pos hg.upper hs
  have hreg (p) : Differentiable ℝ (fun x => frameQuadratic (σ x) p) := by
    simp_rw [hσ]
    exact hq.differentiable p
  have hreg' (p q) : Differentiable ℝ (D q (fun x => frameQuadratic (σ x) p)) := by
    simp_rw [hσ]
    exact fun v => (h₄ v p q).1
  have hfirst (v p q) : |D q (fun x => frameQuadratic (σ x) p) v| ≤
      C₁ / bracket v ^ 2 * ‖p‖ ^ 2 * ‖q‖ := by
    simp_rw [hσ, D, ← Real.norm_eq_abs]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
      (h₃ v p).2 (norm_nonneg _))
  have hsecond (v p q r) : |D r (D q (fun x => frameQuadratic (σ x) p)) v| ≤
      C₂ / bracket v ^ 3 * ‖p‖ ^ 2 * ‖q‖ * ‖r‖ := by
    simp_rw [hσ]
    exact (h₄ v p q).2 r
  refine ⟨hA,hB,hG,hc,hg.pos,?_,hs,?_,entries_regular hreg,partial_regular hreg hreg',?_,?_⟩
  · intro v
    exact (mul_le_mul_of_nonneg_left (le_self_pow₀ (bracket_ge_one v) (by decide))
      (hg.pos v).le).trans (hg.bernstein_reaction_weight hl hL hf.continuous v)
  · intro v p
    exact ((hq.frame_bounds v (σ v) (hσ v)).1 p).1
  · intro v k i j
    refine (first_entry_bound hreg h₁ hfirst v (basis k) i j).trans ?_
    rw [norm_basis, mul_one]
    exact div_le_div_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  · intro v k m i j
    have hv := bracket_pos v
    refine (second_entry_bound hreg hreg' h₂ hsecond v (basis m) (basis k) i j).trans ?_
    rw [norm_basis, norm_basis, mul_one, mul_one]
    exact div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)

/-- Lemma 2.8 for the Hessian square. The time and the solution can vary
after the choice of the common constant. -/
theorem hessian_inequality_of_gaussian (hl : 0 < l) (hL : 0 < L) (hG : 0 ≤ G) :
    ∃ C > (0 : ℝ), ∀ u σ, IsClassicalLandauSolution u σ →
      ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ) →
      ∀ t, 0 < t → GaussianProfile l L (u t) →
      (∀ w, ‖logGradient (u t) w‖ ≤ G * bracket w) → ∀ v,
      higherOperator (σ t v) (8 * π * u t v)
        (fun s x => hessianSquare (u s) x / u s x) t v ≤
        -(secondDissipation (σ t v) (u t) v / u t v) +
        C * (hessianSquare (u t) v / u t v / bracket v + bracket v ^ 3 * u t v) := by
  obtain ⟨A,hA,B,hB,c,hc,hb⟩ := higher_bounds_of_gaussian hl hL hG
  refine ⟨cost (factor A B G) c,cost_pos (factor_pos hA hB hG) hc,?_⟩
  intro u σ h hu t ht hg hs v
  have hf := (h.space t ht).differentiable (by simp)
  exact h.hessian_inequality hu ht (hb _ _ hf hg hs (h.factor t ht)) v

end FengWangKac
