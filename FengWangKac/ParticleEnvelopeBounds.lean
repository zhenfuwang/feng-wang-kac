import FengWangKac.ParticleEnvelopeRadial
import FengWangKac.Initial

/-!
# Global two-sided bounds for the particle density

The constants depend only on the initial bounds and the particle
count. The two stationary comparison densities need not be normalized.
Order preservation gives both bounds at every nonnegative time.
-/

noncomputable section
open MeasureTheory Real

namespace FengWangKac

variable {N : ℕ} {a : InitialBounds} {f : Velocity → ℝ}
  {F : ℝ → Configuration N → ℝ}

private theorem tensor_upper (hf : InitialDensity a f) (V : Configuration N) :
    tensorDensity f V ≤ a.L₀ ^ N * exp (a.L₀⁻¹ * N) * exp (-a.L₀⁻¹ * energy V) := by
  rw [← tensor_gaussian]
  refine Finset.prod_le_prod (fun i _ => (hf.pos (V i)).le) (fun i _ => ?_)
  dsimp only
  rw [neg_mul, ← div_eq_inv_mul, ← neg_div]
  exact hf.gaussian _

private theorem tensor_lower (hf : InitialDensity a f) (V : Configuration N) :
    exp (-log maxwellianScale - 3 / 2 - 8 * a.L₁) ^ N * exp (2 * a.L₁ * N) *
      exp (-(2 * a.L₁) * energy V) ≤ tensorDensity f V := by
  rw [← tensor_gaussian]
  exact Finset.prod_le_prod (fun i _ => mul_nonneg (exp_pos _).le (exp_pos _).le)
    (fun i _ => hf.gaussian_lower (V i))

/-- Comparison with the two stationary Gaussian tensors, uniformly over
initial densities satisfying the given bounds. -/
theorem WeakKacWellPosed.gaussian_envelopes (hw : WeakKacWellPosed N) (a : InitialBounds) :
    ∃ C > (0 : ℝ), ∃ c > (0 : ℝ), ∃ D > (0 : ℝ), ∃ d > (0 : ℝ),
      ∀ (f : Velocity → ℝ) (F : ℝ → Configuration N → ℝ), InitialDensity a f →
        IsWeakKacSolution F → F 0 =ᵐ[volume] tensorDensity f → ∀ t, 0 ≤ t →
          ∀ᵐ V ∂volume, d * exp (-D * energy V) ≤ F t V ∧ F t V ≤ C * exp (-c * energy V) := by
  let C := a.L₀ ^ N * exp (a.L₀⁻¹ * N)
  let c := a.L₀⁻¹
  let D := 2 * a.L₁
  let d := exp (-log maxwellianScale - 3 / 2 - 8 * a.L₁) ^ N * exp (2 * a.L₁ * N)
  have hC : 0 < C := mul_pos (pow_pos a.gaussian_pos _) (exp_pos _)
  have hc : 0 < c := inv_pos.mpr a.gaussian_pos
  have hD : 0 < D := mul_pos zero_lt_two a.gradient_pos
  have hd : 0 < d := by unfold d; positivity
  refine ⟨C,hC,c,hc,D,hD,d,hd,?_⟩
  intro f F hf hF hi t ht
  have h := hw.propagator_carries hF ht
  have hlo := hw.carries_gaussian ht hd hD
  have hup := hw.carries_gaussian ht hC hc
  refine Filter.Eventually.and (hlo.mono h ?_) (h.mono hup ?_)
  · filter_upwards [hi] with V hv
    exact (tensor_lower hf V).trans_eq hv.symm
  · filter_upwards [hi] with V hv
    exact hv.trans_le (tensor_upper hf V)

/-- The Gaussian comparison on a given trajectory with product initial law. -/
theorem IsWeakKacSolution.gaussian_envelope (hF : IsWeakKacSolution F)
    (hw : WeakKacWellPosed N) (hf : InitialDensity a f) (hi : F 0 = tensorDensity f) :
    ∃ C > (0 : ℝ), ∃ c > (0 : ℝ), ∃ D > (0 : ℝ), ∃ d > (0 : ℝ), ∀ t, 0 ≤ t →
      ∀ᵐ V ∂volume, d * exp (-D * energy V) ≤ F t V ∧ F t V ≤ C * exp (-c * energy V) := by
  obtain ⟨C,hC,c,hc,D,hD,d,hd,h⟩ := hw.gaussian_envelopes a
  exact ⟨C,hC,c,hc,D,hD,d,hd,h f F hf hF (Filter.EventuallyEq.of_eq hi)⟩

end FengWangKac
