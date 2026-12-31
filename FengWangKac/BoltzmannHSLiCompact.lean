import FengWangKac.BoltzmannHSLiForm

/-! # Coercivity of each compactly supported radial Gaussian mode -/

noncomputable section

open MeasureTheory Real Set Filter
open scoped Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Fisher.GaussianMode

variable {f g h x z : ℝ → ℝ} {a b c d k m p r s γ ℓ : ℝ}


private theorem vanish_twist (hr : r ∉ tsupport h) (γ : ℝ) :
    twist γ h r = 0 ∧ deriv (twist γ h) r = 0 := by
  have hn : r ∉ tsupport (twist γ h) := mt (@tsupport_mul_subset_right ℝ _ ℝ _
    (fun r => r ^ (γ / 2)) h r) hr
  refine ⟨image_eq_zero_of_notMem_tsupport hn, ?_⟩
  rw [(notMem_tsupport_iff_eventuallyEq.mp hn).deriv_eq]
  simp

private theorem vanish_flux (hr : r ∉ tsupport h) (γ ℓ c : ℝ) :
    flux γ ℓ c h r = 0 := by
  obtain ⟨h₀, h₁⟩ := vanish_twist hr γ
  simp [flux, operatorFlux, greenFlux, firstFlux, expansionFlux, hardyFlux, h₀, h₁]

private theorem compact_int (hk : HasCompactSupport h) (ht : tsupport h ⊆ Ioi 0)
    (hc : ContinuousOn f (Ioi 0)) (he : ∀ r ∉ tsupport h, f r = 0) :
    IntegrableOn f (Ioi 0) := by
  have hf : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro r
    by_cases hr : r ∈ tsupport h
    · exact hc.continuousAt (isOpen_Ioi.mem_nhds (ht hr))
    apply (continuousAt_const (y := (0 : ℝ))).congr
    filter_upwards [(isClosed_tsupport h).isOpen_compl.eventually_mem hr] with x hx
    exact (he x hx).symm
  have hcf : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact hk.isCompact (fun r hr => by
      by_contra hn
      exact hr (he r hn))
  exact (hf.integrable_of_hasCompactSupport hcf).integrableOn

/-- Both integrals in the coercive estimate are finite for smooth radial
tests compactly supported in the positive half-line. -/
theorem coercive_compact (hh : Smooth h) (hk : HasCompactSupport h)
    (ht : tsupport h ⊆ Ioi 0) (hg : γ ^ 2 ∈ Icc (4 : ℝ) 9)
    (hl : 6 ≤ ℓ) (hc : 3 ≤ c) (hd : 0 ≤ d) :
    IntegrableOn (production γ ℓ c d h) (Ioi 0) ∧
    IntegrableOn (lower (twist γ h)) (Ioi 0) ∧
    (∫ r in Ioi 0, lower (twist γ h) r) ≤ ∫ r in Ioi 0, production γ ℓ c d h r := by
  have hi : IntegrableOn (production γ ℓ c d h) (Ioi 0) := by
    apply compact_int hk ht (production_cont hh γ ℓ c d)
    intro r hr
    simp [production, image_eq_zero_of_notMem_tsupport hr]
  have hj : IntegrableOn (lower (twist γ h)) (Ioi 0) := by
    apply compact_int hk ht (lower_cont (hh.tw γ))
    intro r hr
    obtain ⟨h₀, h₁⟩ := vanish_twist hr γ
    simp [lower, h₀, h₁]
  refine ⟨hi, hj, coercive_of_flux hh hg hl hc hd hi hj ?_ ?_⟩
  · have hz : (0 : ℝ) ∉ tsupport h := fun hz => (lt_irrefl (0 : ℝ)) (ht hz)
    apply tendsto_const_nhds.congr'
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      ((isClosed_tsupport h).isOpen_compl.mem_nhds hz)] with r hr
    exact (vanish_flux hr γ ℓ c).symm
  · obtain ⟨R, hR⟩ := hk.isCompact.bddAbove
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop R] with r hr
    exact (vanish_flux (fun hx => hr.not_ge (hR hx)) γ ℓ c).symm

/-- Angular eigenvalue and polynomial coefficients for the quadratic form of
the logarithmic Hessian functional at a normalized Maxwellian. -/
def angular (n : ℕ) := (n : ℝ) * (n + 1 : ℝ)
def linear (p : ℝ) (k : ℕ) := 2 / (p - 1) - 1 + 2 * (k : ℝ)
def constantTerm (p : ℝ) (k : ℕ) := (k : ℝ) * (k + (2 / (p - 1) - 1) : ℝ)

theorem mode_coefficients {n : ℕ} (k : ℕ) (hg : γ ∈ Icc (-3 : ℝ) (-2))
    (hp : p ∈ Ioc (1 : ℝ) (3 / 2)) (hn : 2 ≤ n) :
    γ ^ 2 ∈ Icc (4 : ℝ) 9 ∧ 6 ≤ angular n ∧ 3 ≤ linear p k ∧ 0 ≤ constantTerm p k := by
  have hn' : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
  have h₀ : 4 ≤ 2 / (p - 1) :=
    (le_div_iff₀ (sub_pos.mpr hp.1)).mpr (by linarith [hp.2])
  unfold angular linear constantTerm
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · nlinarith [hg.2]
  · nlinarith [hg.1, hg.2]
  · nlinarith
  · linarith
  · exact mul_nonneg hk (by linarith)

/-- The radial scalar form for each angular degree at least two and arbitrary
center Hermite degree. This theorem only concerns the Gaussian quadratic
form. No nonlinear production sign is assumed. -/
theorem mode_compact {n : ℕ} (k : ℕ) (hg : γ ∈ Icc (-3 : ℝ) (-2))
    (hp : p ∈ Ioc (1 : ℝ) (3 / 2)) (hn : 2 ≤ n) (hh : Smooth h)
    (hk : HasCompactSupport h) (ht : tsupport h ⊆ Ioi 0) :
    0 ≤ ∫ r in Ioi 0, production γ (angular n) (linear p k) (constantTerm p k) h r := by
  obtain ⟨hg', hl, hc, hd⟩ := mode_coefficients k hg hp hn
  refine le_trans ?_ (coercive_compact hh hk ht hg' hl hc hd).2.2
  exact setIntegral_nonneg measurableSet_Ioi (fun _ hr => lower_nonneg _ hr)

end Fisher.GaussianMode
end FengWangKac.Boltzmann
