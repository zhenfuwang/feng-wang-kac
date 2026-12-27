import FengWangKac.BoltzmannPovzner
import FengWangKac.BoltzmannLocalization

/-! # Empirical moments as tests on an invariant energy region -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B : ℝ → ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {g : Velocity → ℝ}

theorem measurable_hardTail (γ R : ℝ) : Measurable (hardTail γ R) := by
  unfold hardTail
  exact Measurable.ite (measurableSet_le measurable_const measurable_id) (by fun_prop)
    measurable_const

theorem measurable_Tmoment (γ R : ℝ) : Measurable (Tmoment (n := n) γ R) :=
  measurable_sampleMean ((measurable_hardTail γ R).comp (by fun_prop : Measurable
    (fun v : Velocity => ‖v‖^2)))

theorem measurable_Pmoment (R : ℝ) : Measurable (Pmoment (n := n) R) :=
  measurable_sampleMean ((measurable_psi R).comp (by fun_prop : Measurable
    (fun v : Velocity => ‖v‖^2)))

theorem Sector.sample_test (hs : Sector S D) (hg : Measurable g)
    (hb : ∀ v, ‖v‖ ≤ D → |g v| ≤ M) :
    MemLp (S.indicator (sampleMean g)) 2 := by
  refine memLp_supported (B := (n:ℝ)⁻¹ * (n*M)) hs.measurable hs.finite
    ((measurable_sampleMean hg).indicator hs.measurable).aestronglyMeasurable ?_
  filter_upwards with V
  by_cases hv : V ∈ S
  · rw [indicator_of_mem hv,indicator_of_mem hv,sampleMean,sampleSum,norm_mul,
      Real.norm_of_nonneg (by positivity : 0 ≤ (n:ℝ)⁻¹)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine (norm_sum_le _ _).trans ?_
    simpa using Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => hb (V i) (hs.bounded V hv i))
  simp [hv]

theorem Sector.psi_test (hs : Sector S D) (hR : 1 ≤ R) :
    MemLp (S.indicator (Pmoment R)) 2 := by
  refine hs.sample_test (g := fun v => psi R (‖v‖^2)) (M := (D^2)^2)
    ((measurable_psi R).comp (by fun_prop : Measurable (fun v : Velocity => ‖v‖^2))) ?_
  intro v hv
  rw [abs_of_nonneg (psi_nonneg R (sq_nonneg _))]
  exact (psi_upper hR (sq_nonneg _)).trans
    (pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg v) hv 2) 2)

theorem SectorLaw.truncate (hx : SectorLaw S x) (G : Configuration n → ℝ) :
    (fun V => x V * S.indicator G V) =ᵐ[volume] (fun V => x V * G V) := by
  filter_upwards [hx.support] with V hv
  by_cases hz : x V = 0
  · simp [hz]
  rw [indicator_of_mem (hv hz)]

theorem SectorLaw.integrable_test (hx : SectorLaw S x) (hg : MemLp (S.indicator G) 2) :
    Integrable (fun V => x V * G V) :=
  ((Lp.memLp x).integrable_mul hg).congr (hx.truncate G)

theorem SectorLaw.moments (hx : SectorLaw S x) (hs : Sector S D)
    (hγ : 0 < γ) (hR : 1 ≤ R) :
    Integrable (fun V => x V * Tmoment γ R V) ∧
    Integrable (fun V => x V * Bmoment R V) ∧
    Integrable (fun V => x V * Pmoment R V) := by
  refine ⟨hx.integrable_test ?_,hx.integrable_test ?_,hx.integrable_test (hs.psi_test hR)⟩
  · refine hs.sample_test (g := fun v => hardTail γ R (‖v‖^2)) (M := hardTail γ R (D^2))
      ((measurable_hardTail γ R).comp (by fun_prop : Measurable (fun v : Velocity => ‖v‖^2))) ?_
    intro v hv
    rw [abs_of_nonneg (hardTail_nonneg γ R (sq_nonneg _))]
    exact hardTail_mono hγ R (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg v) hv 2)
  refine hs.sample_test (M := D^2) (measurable_window R) ?_
  intro v hv
  rw [abs_of_nonneg (window_nonneg R v)]
  exact (tailEnergy_bounds R (sq_nonneg _)).2.trans (pow_le_pow_left₀ (norm_nonneg v) hv 2)

end FengWangKac.Boltzmann
