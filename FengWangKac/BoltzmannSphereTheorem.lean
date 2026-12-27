import FengWangKac.BoltzmannThermal
import FengWangKac.BoltzmannSphereMarginal

/-! # Hard-sphere theorem with the cited estimates stated in velocity variables -/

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

/-- Besides the conservative evolution, the continuum inputs are the initial lower
bound, global upper and late lower Gaussian bounds, and an exponential L¹ estimate.
The Maxwellian can have any positive temperature and any mean. -/
theorem hard_sphere_rates {τ : ℝ} (w : Velocity) (hτ : 0 < τ)
    (hu : SphereEvolution u E) (h : SphereEnvelopes u c₀ A₀ c₁ A₁ C a)
    (hD : 0 ≤ D) (hδ : 0 < δ)
    (he : ∀ t, 0 ≤ t → (∫ v, |u t v - thermal τ w v|) ≤ D * exp (-δ*t))
    (hs : 0 < s) (hs' : 2*s ≤ 1) (ha : s < a / sphereExponent A₀ A₁) :
    ∃ K > (0:ℝ), ∃ P > (0:ℝ), ∃ r > (0:ℝ), ∀ n : ℕ, 2 ≤ n →
      ∃ X : ℝ → State n, LocalSolution (full hardSphere 1) (u 0) C a X ∧
        SphereRates s K P r X u ∧
        (∀ T η : ℝ, 0 < η → ∀ t ∈ Icc 0 T,
          normalizedEntropy (X t) (tensorDensity (u t)) ≤
            finiteFactor K T η * (n:ℝ)^(-kappa s + η)) ∧
        (∀ t, 0 ≤ t → ∀ j : ℕ, 0 < j → ∀ hj : j ≤ n,
          (∫ V, |marginalDensity hj (X t) V - tensorDensity (u t) V|) ≤
            √(2*j*(P * exp (-r*√(log n))))) ∧
        ∀ Y : ℝ → State n, ∀ C' a', 0 < a' → LocalSolution (full hardSphere 1) (u 0) C' a' Y →
          ∀ t, 0 ≤ t → X t = Y t := by
  obtain ⟨_,_,_,_,hr⟩ := thermal_relaxation (u := u) hτ w hD hδ he
  obtain ⟨K,hK,P,hP,r,hR,h₀⟩ := hard_spheres (hu.gaussian h) hu.equation hr hs hs' ha
  refine ⟨K,hK,P,hP,r,hR,fun n hn => ?_⟩
  obtain ⟨X,hX,hx,hy⟩ := h₀ n hn
  exact ⟨X,hX,hx,fun _ _ hη _ ht => hx.finite_power hn hK hη ht,
    fun _ ht _ hj hjn => (hx.marginal hX (hu.gaussian h) ht hj hjn).2.2,hy⟩

end FengWangKac.Boltzmann
