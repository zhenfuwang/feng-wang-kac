import FengWangKac.BoltzmannHSEContinuum

/-! # The hard-sphere particle estimates from the initial datum alone -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann.HSE
open HardRelaxation

variable {u u' : ℝ → Velocity → ℝ} {f g : Velocity → ℝ}
variable {c C a A c' C' a' A' K E T S t r D δ : ℝ} {v w : Velocity}


/-- The estimates for a given admissible choice of the parameter `s`.
`SphereRates` contains both the all-time pointwise bound and the bound
for the supremum over the half-line. -/
def Estimates (f : Velocity → ℝ) (u : ℝ → Velocity → ℝ) (C a s : ℝ) : Prop :=
  ∃ K > (0:ℝ), ∃ P > (0:ℝ), ∃ r > (0:ℝ), ∀ n : ℕ, 2 ≤ n →
    ∃ X : ℝ → State n, LocalSolution (full hardSphere 1) f C a X ∧
      SphereRates s K P r X u ∧
      (∀ T η : ℝ, 0 < η → ∀ t ∈ Icc 0 T,
        normalizedEntropy (X t) (tensorDensity (u t)) ≤
          finiteFactor K T η * (n:ℝ)^(-kappa s + η)) ∧
      (∀ t, 0 ≤ t → ∀ j : ℕ, 0 < j → ∀ hj : j ≤ n,
        (∫ V, |marginalDensity hj (X t) V - tensorDensity (u t) V|) ≤
          √(2*j*(P * exp (-r*√(log n))))) ∧
      ∀ Y : ℝ → State n, ∀ C' a', 0 < a' → LocalSolution (full hardSphere 1) f C' a' Y →
        ∀ t, 0 ≤ t → X t = Y t

theorem Solution.estimates {s : ℝ} (hu : Solution f u c C a A)
    (hs : 0 < s) (hs' : 2*s ≤ 1) (ha : s < a/A) : Estimates f u C a s := by
  rw [← hu.initial]
  exact hard_spheres_from_gaussians hu.gaussian hu.conservative.equation hs hs' ha

/-- A conservative solution with exponential Maxwellian relaxation and
all the hard-sphere rates, including the full range of exponents allowed
by its uniform Gaussian bounds. -/
theorem rates (hf : TwoGaussians f c C a A) (hm : Measurable f) (hp : PositiveDensity f) :
    ∃ u c' C' a' A', Solution f u c' C' a' A' ∧
      (∃ s > (0:ℝ), 0 < kappa s ∧ Estimates f u C' a' s) ∧
      ∀ s : ℝ, 0 < s → 2*s ≤ 1 → s < a'/A' → Estimates f u C' a' s := by
  obtain ⟨u,c',C',a',A',hu⟩ := continuum hf hm hp
  obtain ⟨s,hs,hs',ha⟩ := hu.admissible
  exact ⟨u,c',C',a',A',hu,⟨s,hs,div_pos hs (by linarith only [hs']),
    hu.estimates hs hs' ha⟩,fun _ => hu.estimates⟩

end FengWangKac.Boltzmann.HSE
