import FengWangKac.KacFisherPropagationFisherTest
import FengWangKac.KacFisherPropagationWeakLimit
import Mathlib.Algebra.QuadraticDiscriminant

/-!
# Sharp Fisher bounds at every endpoint

The squared norm of a compact test and its divergence are admissible
continuous observables. Passing the quadratic inequality to the
limit therefore requires no compactness of logarithmic derivatives.
The discriminant gives the exact square root of the initial Fisher
information, with the same bound for every particle.
-/

noncomputable section
open MeasureTheory Real Filter Set
open scoped ContDiff Topology

namespace FengWangKac.KacFisherPropagation

private theorem quadratic {I D B : ℝ} (hI : 0 ≤ I) (h : ∀ b : ℝ, 2*b*D ≤ I + b^2 * B) :
    |D| ≤ √I * √B := by
  have hd : discrim B (-2*D) I ≤ 0 :=
    discrim_le_zero fun x => by linarith only [h x]
  rw [discrim] at hd
  rw [← sqrt_sq_eq_abs,← sqrt_mul hI]
  exact sqrt_le_sqrt (by linarith only [hd])

variable {N : ℕ} [NeZero N] {a : InitialBounds} {f : Velocity → ℝ}
  {P : Level → ℕ → Configuration N → ℝ} {G : ℝ → Configuration N → ℝ}

theorem Endpoint.fisher (e : Endpoint P G) (p : Orbit (tensorDensity f) P)
    (hf : InitialDensity a f) (t : ℝ) (ht : 0 ≤ t) : ParticleFisherBound (G t) (√a.I₀) := by
  intro i X hx hk
  obtain ⟨W,hw,he,hu,ho⟩ := weight_on_compact hk.isCompact
  have hI : 0 ≤ a.I₀ := by
    rw [← hf.fisher]
    exact integral_nonneg fun V => mul_nonneg (sq_nonneg _) (hf.nonneg V)
  apply quadratic hI
  intro b
  have hdiv := e t ht _ (continuous_particleDivergence hx i) (compact_div_one hk i)
  have hsq := e t ht _ (hx.continuous.norm.pow 2) (compact_sq_norm hk)
  have herr := (((size_limit.const_mul (t+1)).mul_const (∫ V, W V)).div_const N).const_add a.I₀
  rw [mul_zero,zero_mul,zero_div,add_zero] at herr
  refine le_of_tendsto_of_tendsto (hdiv.const_mul (2*b)) (herr.add (hsq.const_mul (b^2))) ?_
  filter_upwards [p.coordinate_bound hf hw he hu i ht] with j hj
  exact (fisher_test (p.smooth j (frameIndex j t)) (p.positive j _) hw hx hk ho i b).trans
    (add_le_add hj le_rfl)

end FengWangKac.KacFisherPropagation
