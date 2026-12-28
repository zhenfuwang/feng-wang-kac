import FengWangKac.BoltzmannSphereGaussianRates
import FengWangKac.BoltzmannSphereTheorem

/-! # Hard spheres with a late Gaussian lower bound and a conservative evolution -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B : ℝ → ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {X Y : ℝ → State n} {C' a' : ℝ}
variable {g : Velocity → ℝ} {d m l r δ q : ℝ}
variable {E c₀ C₀ a₀ A₀ c₁ A₁ : ℝ}

/-- The initial lower Gaussian covers short times. The late lower bound can
have a different exponent, and the limiting Maxwellian is computed from the data. -/
theorem SphereEvolution.gaussian_rates (hu : SphereEvolution u E)
    (h : SphereEnvelopes u c₀ A₀ c₁ A₁ C a)
    (hs : 0 < s) (hs' : 2*s ≤ 1) (ha : s < a / sphereExponent A₀ A₁) :
    HardRelaxation.MaxwellianLimit u ∧
    (∃ K > (0:ℝ), ∃ P > (0:ℝ), ∃ r > (0:ℝ), ∀ n : ℕ, 2 ≤ n →
      ∃ X : ℝ → State n, LocalSolution (full hardSphere 1) (u 0) C a X ∧
        SphereRates s K P r X u ∧
        (∀ T η : ℝ, 0 < η → ∀ t ∈ Icc 0 T,
          normalizedEntropy (X t) (tensorDensity (u t)) ≤
            finiteFactor K T η * (n:ℝ)^(-kappa s + η)) ∧
        (∀ t, 0 ≤ t → ∀ j : ℕ, 0 < j → ∀ hj : j ≤ n,
          (∫ V, |marginalDensity hj (X t) V - tensorDensity (u t) V|) ≤
            √(2*j*(P * exp (-r*√(log n))))) ∧
        ∀ Y : ℝ → State n, ∀ C' a', 0 < a' → LocalSolution (full hardSphere 1) (u 0) C' a' Y →
          ∀ t, 0 ≤ t → X t = Y t) :=
  ⟨HardRelaxation.limit_ae (hu.gaussian h) hu.equation,
    hard_spheres_from_gaussians (hu.gaussian h) hu.equation hs hs' ha⟩

end FengWangKac.Boltzmann
