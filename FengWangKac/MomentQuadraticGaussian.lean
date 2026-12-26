import FengWangKac.MomentQuadratic
import FengWangKac.MomentQuadraticExterior
import FengWangKac.MomentRadialDecay

/-!
# Gaussian and inverse quadratic decay from the fourteenth moment

Finite-interval Gaussian comparison first gives mass conservation.
The absolute gradient estimate and interpolation give an exponent
strictly above one. A second comparison gives a uniform Gaussian.
-/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff

namespace FengWangKac

variable {K M : ℝ} {n : ℕ}

/-- The constants are uniform in the trajectory and time. -/
theorem gaussian_upper_of_bounded_moment (a : InitialBounds) (hK : 0 < K) (hM : 0 < M)
    (hn : 14 ≤ n) :
    ∃ A > (0 : ℝ), ∃ α > (0 : ℝ), ∀ u σ, InitialDensity a (u 0) → IsClassicalLandauSolution u σ →
      ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ) →
      ContinuousOn (fun z : ℝ × Velocity => logHessian (u z.1) z.2) (Ici 0 ×ˢ univ) →
      (∀ t, 0 ≤ t → ∀ v, u t v ≤ K) →
      (∀ t, 0 ≤ t → Integrable (fun v => bracket v ^ n * u t v)) →
      (∀ t, 0 ≤ t → (∫ v, bracket v ^ n * u t v) ≤ M) →
      ∀ t, 0 ≤ t → ∀ v, u t v ≤ A * exp (-α * ‖v‖ ^ 2) := by
  obtain ⟨B,hB,β,hβ,r,hr,hb⟩ := finite_gaussian_upper_of_order a hK hM (by omega : 4 ≤ n)
  obtain ⟨C,hC,c,hc,hq⟩ := moment_radial_trace hK hM (by omega : 5 ≤ n)
  obtain ⟨P,hP,hp⟩ := moment_decay_of_normalized (n - 9) a hK hM
  have he : 1 < (↑(n - 9 : ℕ) : ℝ) / 4 := by
    rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 4),one_mul]
    exact_mod_cast (by omega : 4 < n - 9)
  obtain ⟨A,hA,α,hα,hg⟩ := gaussian_upper_of_superlinear a he hP hC hc
  refine ⟨A,hA,α,hα,?_⟩
  intro u σ hi h hs hh hu hint hm
  have hmass := h.mass_of_finite_upper hi hs hB hβ hr (hb u σ hi h hu hint hm)
  rw [Nat.sub_add_cancel (by omega : 9 ≤ n)] at hp
  have hcoeff (t : ℝ) (ht : 0 < t) (v : Velocity) :=
    hq _ (h.nonneg t ht.le) (hmass t ht.le) (hu t ht.le) (hint t ht.le) (hm t ht.le)
      v (σ t v) (h.factor t ht v)
  exact hg u σ hi h (hp u σ hi h hs hh hmass hu hint hm)
    (fun t ht v => (hcoeff t ht v).2) (fun t ht v => (hcoeff t ht v).1)

/-- The fourteenth moment also suffices for the inverse quadratic bound. -/
theorem quadratic_decay_of_bounded (a : InitialBounds) (hK : 0 < K) (hM : 0 < M)
    (hn : 14 ≤ n) :
    ∃ P > (0 : ℝ), ∀ u σ, InitialDensity a (u 0) → IsClassicalLandauSolution u σ →
      ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ) →
      ContinuousOn (fun z : ℝ × Velocity => logHessian (u z.1) z.2) (Ici 0 ×ˢ univ) →
      (∀ t, 0 ≤ t → ∀ v, u t v ≤ K) →
      (∀ t, 0 ≤ t → Integrable (fun v => bracket v ^ n * u t v)) →
      (∀ t, 0 ≤ t → (∫ v, bracket v ^ n * u t v) ≤ M) →
      ∀ t, 0 ≤ t → ∀ v, u t v ≤ P / bracket v ^ 2 := by
  obtain ⟨A,hA,α,hα,hg⟩ := gaussian_upper_of_bounded_moment a hK hM hn
  refine ⟨A * exp α / α,by positivity,?_⟩
  intro u σ hi h hs hh hu hint hm t ht v
  refine (hg u σ hi h hs hh hu hint hm t ht v).trans ?_
  rw [le_div_iff₀ (pow_pos (bracket_pos v) 2)]
  have hb : bracket v ^ 2 ≤ exp (α * bracket v ^ 2) / α := by
    rw [le_div_iff₀' hα]
    linarith only [add_one_le_exp (α * bracket v ^ 2)]
  refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq ?_
  rw [← mul_div_assoc,mul_assoc,← exp_add,bracket_sq]
  ring_nf

end FengWangKac
