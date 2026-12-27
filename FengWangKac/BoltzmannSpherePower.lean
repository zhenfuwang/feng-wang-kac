import FengWangKac.BoltzmannHardSpheres

/-! # The finite-time power corollary, including the endpoint exponent one -/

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
variable {η : ℝ}

def finiteFactor (K T η : ℝ) := K * exp ((K*T)^2 / (4*η))

theorem finiteFactor_pos (hK : 0 < K) (T η : ℝ) : 0 < finiteFactor K T η :=
  mul_pos hK (exp_pos _)

theorem finite_exponent (hn : 2 ≤ n) (hK : 0 < K) (ht : t ≤ T) (hη : 0 < η) (s : ℝ) :
    K * (n:ℝ)^(-kappa s) * exp (K*t*√(log n)) ≤
      finiteFactor K T η * (n:ℝ)^(-kappa s + η) := by
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have he : K*T*√(log n) - η*log n ≤ (K*T)^2/(4*η) := by
    rw [le_div_iff₀ (by positivity : (0:ℝ) < 4*η)]
    have h := sq_nonneg (K*T-2*η*√(log n))
    rw [sub_sq,mul_pow (2*η),Real.sq_sqrt (log_particles_pos hn).le] at h
    linarith only [h]
  rw [finiteFactor,mul_assoc,mul_assoc K (exp _),Real.rpow_def_of_pos hp,Real.rpow_def_of_pos hp,
    ← exp_add,← exp_add]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hK.le
  linarith only [he,mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht hK.le)
    (sqrt_nonneg (log n))]

theorem SphereRates.finite_power (hr : SphereRates s K M r X u) (hn : 2 ≤ n)
    (hK : 0 < K) (hη : 0 < η) (ht : t ∈ Icc 0 T) :
    normalizedEntropy (X t) (tensorDensity (u t)) ≤
      finiteFactor K T η * (n:ℝ)^(-kappa s + η) :=
  (hr.finite t ht.1).trans (finite_exponent hn hK ht.2 hη s)

theorem kappa_half : kappa (1/2) = 1 := by norm_num [kappa]

theorem hard_spheres_endpoint (h : GaussianBoundsAE u c C a A)
    (hq : ∀ T, 0 ≤ T → SolvesCutoff (full hardSphere 1) u T)
    (hr : ExponentialRelaxation u g d M l L D δ) (ha : 1/2 < a/A) :
    ∃ K > (0:ℝ), ∃ P > (0:ℝ), ∃ r > (0:ℝ), ∀ n : ℕ, 2 ≤ n →
      ∃ X : ℝ → State n, LocalSolution (full hardSphere 1) (u 0) C a X ∧
        SphereRates (1/2) K P r X u ∧
        ∀ t, 0 ≤ t → normalizedEntropy (X t) (tensorDensity (u t)) ≤
          K / n * exp (K*t*√(log n)) := by
  obtain ⟨K,hK,P,hP,r,hR,h₀⟩ := hard_spheres h hq hr (by norm_num) (by norm_num) ha
  refine ⟨K,hK,P,hP,r,hR,fun n hn => ?_⟩
  obtain ⟨X,hX,hx,_⟩ := h₀ n hn
  refine ⟨X,hX,hx,fun t ht => ?_⟩
  rw [div_eq_mul_inv]
  simpa only [kappa_half,Real.rpow_neg_one] using hx.finite t ht

end FengWangKac.Boltzmann
