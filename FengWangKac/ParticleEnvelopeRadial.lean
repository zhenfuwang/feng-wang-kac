import FengWangKac.Equilibrium
import FengWangKac.WeakLocalization

/-!
# Invariance of radial densities under the Kac propagator

Smooth positive functions of total energy are stationary whenever they
have finite nonzero mass. We divide by the product Maxwellian, use the
resulting radial multiplier in the weak equation, and restore the mass
by linearity of the Markov operator.
-/

noncomputable section
open MeasureTheory Real
open scoped ContDiff

namespace FengWangKac

variable {N : ℕ} {t c C : ℝ}

/-- The shift by N accounts for the constant term in the total energy. -/
theorem tensor_gaussian (C c : ℝ) (V : Configuration N) :
    tensorDensity (fun v => C * exp (-c * ‖v‖ ^ 2)) V =
      C ^ N * exp (c * N) * exp (-c * energy V) := by
  have he : c * N + -c * energy V = -c * (∑ i, ‖V i‖ ^ 2) := by rw [energy_eq]; ring
  rw [mul_assoc, ← exp_add, he]
  simp only [tensorDensity, Finset.mul_sum, exp_sum, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem particle_gaussian_mass_pos (hC : 0 < C) (hc : 0 < c) :
    0 < ∫ V : Configuration N, C * exp (-c * energy V) := by
  let g := fun v : Velocity => exp (-c * ‖v‖ ^ 2)
  have he : (fun V : Configuration N => C * exp (-c * energy V)) =
      fun V => (C * exp (-c * N)) * tensorDensity g V := by
    funext V
    simp only [g, energy_eq, mul_add, exp_add, Finset.mul_sum, exp_sum, tensorDensity, mul_assoc]
  have hg : 0 < ∫ v, g v := by
    unfold g
    rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hc]
    positivity
  rw [he, integral_const_mul, integral_tensorDensity]
  positivity

namespace WeakKacWellPosed

theorem carries_radial (hw : WeakKacWellPosed N) (ht : 0 ≤ t) {Y : ℝ → ℝ}
    (hy : ContDiff ℝ ∞ Y) (hn : ∀ r, 0 ≤ r → 0 ≤ Y r)
    (hm : 0 < ∫ V : Configuration N, Y (energy V)) :
    (hw.propagator t ht).Carries (Y ∘ energy) (Y ∘ energy) := by
  let p := ∫ V : Configuration N, Y (energy V)
  let ψ := fun r => Y r / maxwellianRadial N r
  have hM (r : ℝ) : 0 < maxwellianRadial N r :=
    mul_pos (pow_pos (inv_pos.mpr maxwellianScale_pos) _) (exp_pos _)
  have hψ : ContDiff ℝ ∞ ψ := hy.div (maxwellianRadial_smooth N) fun r => (hM r).ne'
  have hψ₀ (r) (hr : 0 ≤ r) : 0 ≤ ψ r := div_nonneg (hn r hr) (hM r).le
  have hpoint (V : Configuration N) : ψ (energy V) * tensorDensity maxwellian V = Y (energy V) := by
    rw [tensorDensity_maxwellian]
    exact div_mul_cancel₀ _ (hM _).ne'
  have hp : (∫ V : Configuration N, ψ (energy V) * tensorDensity maxwellian V) = p :=
    integral_congr_ae (ae_of_all _ hpoint)
  have hs := (maxwellian_stationary (N := N)).localized_radial hψ hψ₀ hm hp
  have h := (hw.propagator_carries hs ht).smul p
  have he : (fun V : Configuration N =>
      p * localizedDensity (ψ ∘ energy) (tensorDensity maxwellian) p V) = Y ∘ energy := by
    funext V
    rw [localizedDensity, mul_div_cancel₀ _ hm.ne', Function.comp_apply, hpoint]
    rfl
  rw [he] at h
  exact h

theorem carries_gaussian (hw : WeakKacWellPosed N) (ht : 0 ≤ t) (hC : 0 < C) (hc : 0 < c) :
    (hw.propagator t ht).Carries (fun V => C * exp (-c * energy V))
      (fun V => C * exp (-c * energy V)) :=
  hw.carries_radial ht (Y := fun r => C * exp (-c * r)) (by fun_prop)
    (fun _ _ => mul_nonneg hC.le (exp_pos _).le) (particle_gaussian_mass_pos hC hc)

end WeakKacWellPosed
end FengWangKac
