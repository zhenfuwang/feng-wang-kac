import FengWangKac.BoltzmannHSLiBoundary
import FengWangKac.BoltzmannHSLiCompact

/-! # Nonnegativity of the radial polynomial Gaussian modes -/

noncomputable section

open MeasureTheory Real Set Filter
open scoped Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Fisher.GaussianMode

variable {f g h x z : ℝ → ℝ} {a b c d k m p r s γ ℓ : ℝ}


/-- Every mode carrying a nonzero value in the positive half-line has
strictly positive lower energy whenever this energy is integrable. -/
theorem lower_pos (hh : Smooth h) (hi : IntegrableOn (lower (twist γ h)) (Ioi 0))
    (hr : 0 < r) (hne : h r ≠ 0) : 0 < ∫ s in Ioi 0, lower (twist γ h) s := by
  have hnn : 0 ≤ᶠ[ae (volume.restrict (Ioi 0))] lower (twist γ h) :=
    (ae_restrict_mem measurableSet_Ioi).mono (fun _ hs => lower_nonneg _ hs)
  have hneq : lower (twist γ h) r ≠ 0 := by
    have hw := weight_pos hr
    have hz : twist γ h r ≠ 0 := mul_ne_zero (Real.rpow_pos_of_pos hr _).ne' hne
    have hs := sq_pos_of_ne_zero hz
    unfold lower
    positivity
  have hn := (lower_cont (hh.tw γ)).continuousAt (isOpen_Ioi.mem_nhds hr)
  exact (setIntegral_pos_iff_support_of_nonneg_ae hnn hi).mpr
    (volume.measure_pos_of_mem_nhds (inter_mem (hn.eventually_ne hneq)
      (isOpen_Ioi.mem_nhds hr)))

/-- Coercivity for every polynomial test with a quadratic factor. The
strict lower endpoint on γ is a consequence of radial integrability. -/
theorem coercive_polynomial (hg : Poly g) (hγ : γ ∈ Ioc (-3 : ℝ) (-2))
    (hl : 6 ≤ ℓ) (hc : 3 ≤ c) (hd : 0 ≤ d) :
    IntegrableOn (production γ ℓ c d (quadratic g)) (Ioi 0) ∧
    IntegrableOn (lower (twist γ (quadratic g))) (Ioi 0) ∧
    (∫ r in Ioi 0, lower (twist γ (quadratic g)) r) ≤
      ∫ r in Ioi 0, production γ ℓ c d (quadratic g) r := by
  have hi := production_integrable hg hγ.1 ℓ c d
  have hj := lower_integrable hg hγ.1
  obtain ⟨hz, ht⟩ := flux_limits hg hγ.1 ℓ c
  refine ⟨hi, hj, coercive_of_flux hg.quad.smooth ?_ hl hc hd hi hj hz ht⟩
  exact ⟨by nlinarith [hγ.2], by nlinarith [hγ.1, hγ.2]⟩

/-- Regular radial factor attached to a harmonic of degree n. -/
def regular (n : ℕ) (P : Polynomial ℝ) (r : ℝ) := r ^ n * P.eval (r ^ 2)

private theorem quadratic_regular {n : ℕ} (hn : 2 ≤ n) (P : Polynomial ℝ) :
    ∃ g, Poly g ∧ regular n P = quadratic g := by
  have hp : Poly (fun r => P.eval (r ^ 2)) :=
    ⟨P.comp (Polynomial.X ^ 2), by simp [Polynomial.eval_comp]⟩
  refine ⟨_, (Poly.var.pow (n - 2)).mul hp, ?_⟩
  ext r
  unfold regular quadratic
  rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hn]

theorem mode_regular_coercive {n : ℕ} (k : ℕ) (hγ : γ ∈ Ioc (-3 : ℝ) (-2))
    (hp : p ∈ Ioc (1 : ℝ) (3 / 2)) (hn : 2 ≤ n) (P : Polynomial ℝ) :
    IntegrableOn (production γ (angular n) (linear p k) (constantTerm p k)
      (regular n P)) (Ioi 0) ∧
    IntegrableOn (lower (twist γ (regular n P))) (Ioi 0) ∧
    (∫ r in Ioi 0, lower (twist γ (regular n P)) r) ≤ ∫ r in Ioi 0,
      production γ (angular n) (linear p k) (constantTerm p k) (regular n P) r := by
  obtain ⟨_, hl, hc, hd⟩ := mode_coefficients k (Ioc_subset_Icc_self hγ) hp hn
  obtain ⟨g, hg, he⟩ := quadratic_regular hn P
  rw [he]
  exact coercive_polynomial hg hγ hl hc hd

/-- Nonnegative scalar radial contribution for any regular polynomial mode.
This is a statement about quadratic forms at the Gaussian reference state. -/
theorem mode_regular {n : ℕ} (k : ℕ) (hγ : γ ∈ Ioc (-3 : ℝ) (-2))
    (hp : p ∈ Ioc (1 : ℝ) (3 / 2)) (hn : 2 ≤ n) (P : Polynomial ℝ) :
    0 ≤ ∫ r in Ioi 0,
      production γ (angular n) (linear p k) (constantTerm p k) (regular n P) r :=
  le_trans (setIntegral_nonneg measurableSet_Ioi (fun _ hr => lower_nonneg _ hr))
    (mode_regular_coercive k hγ hp hn P).2.2

theorem mode_regular_pos {n : ℕ} (k : ℕ) (hγ : γ ∈ Ioc (-3 : ℝ) (-2))
    (hp : p ∈ Ioc (1 : ℝ) (3 / 2)) (hn : 2 ≤ n) (P : Polynomial ℝ)
    (hr : 0 < r) (hne : regular n P r ≠ 0) :
    0 < ∫ s in Ioi 0,
      production γ (angular n) (linear p k) (constantTerm p k) (regular n P) s := by
  obtain ⟨_, hi, hl⟩ := mode_regular_coercive k hγ hp hn P
  refine lt_of_lt_of_le (lower_pos ?_ hi hr hne) hl
  obtain ⟨g, hg, he⟩ := quadratic_regular hn P
  rw [he]
  exact hg.quad.smooth

end Fisher.GaussianMode
end FengWangKac.Boltzmann
