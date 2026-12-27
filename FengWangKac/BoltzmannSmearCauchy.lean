import FengWangKac.BoltzmannMaxwellUniqueness
import FengWangKac.BoltzmannInverseTest

/-! # Uniform Cauchy estimates after Gaussian smoothing -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : ℝ → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν ρ : Measure Velocity} {I : Finset (Fin n)}
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m m' : ℝ → Measure Velocity} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}

theorem smear_quadratic [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (ha : 0 < a) (hC : 0 ≤ C)
    (h : ∀ ξ, ‖fourier μ ξ - fourier ν ξ‖ ≤ C*‖ξ‖^2) (v : Velocity) :
    ‖smear a μ v - smear a ν v‖ ≤ thermalScale a * (C*momentBound (a⁻¹) 2) := by
  rw [← Complex.norm_real,smear_sub_inversion ha,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (thermalScale_pos ha).le]
  exact mul_le_mul_of_nonneg_left (inverseWave_norm
    (((thermal_proxy (inv_pos.mpr ha)).powers 2).scale hC) h v) (thermalScale_pos ha).le

def densityCost (a τ ε : ℝ) (b : Angular) :=
  thermalScale a * (96*τ*angleTail b ε*momentBound (a⁻¹) 2)

theorem densityCost_nonneg (ha : 0 < a) (hτ : 0 ≤ τ) (ε : ℝ) (b : Angular) :
    0 ≤ densityCost a τ ε b := by
  have hu := momentBound_nonneg (thermal_proxy (inv_pos.mpr ha)) 2
  have hε := angleTail_nonneg b ε
  have h := thermalScale_pos ha
  unfold densityCost
  positivity

theorem densityCost_limit (hb : b.Folded) (a τ : ℝ) :
    Tendsto (fun ε => densityCost a τ ε b) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  simpa only [densityCost,mul_zero,zero_mul] using
    (((angleTail_limit hb).const_mul (96*τ)).mul_const (momentBound (a⁻¹) 2)).const_mul (thermalScale a)

theorem LaplaceBound.density_cauchy [IsProbabilityMeasure μ] (h : LaplaceBound μ τ)
    (ha : 0 < a) (he : GoodCut b ε) (hd : GoodCut b δ) (hl : δ ≤ ε)
    (ht : 0 ≤ t) (v : Velocity) :
    ‖wildDensity (angleCut b ε) a μ t v - wildDensity (angleCut b δ) a μ t v‖ ≤
      densityCost a τ ε b * t := by
  haveI := wild_prob (μ := μ) he.cutoff ht
  haveI := wild_prob (μ := μ) hd.cutoff ht
  have hε := angleTail_nonneg b ε
  have hτ := h.nonnegative
  rw [wildDensity,wildDensity,smearCurve_eq _ _ ht,smearCurve_eq _ _ ht]
  refine (smear_quadratic ha (by positivity) (h.wild_cauchy he hd hl ht) v).trans_eq ?_
  unfold densityCost
  ring

theorem cut_cauchy {Y : Type*} [MetricSpace Y] {u : ℝ → Y} {D : ℝ → ℝ}
    (hb : b.Folded) (hd : Tendsto D (𝓝[>] (0:ℝ)) (𝓝 0))
    (he : ∀ ε δ, GoodCut b ε → GoodCut b δ → δ ≤ ε → dist (u ε) (u δ) ≤ D ε) :
    Cauchy (map u (𝓝[>] (0:ℝ))) := by
  refine Metric.cauchy_iff.mpr ⟨inferInstance,fun r hr => ?_⟩
  let S := {ε | GoodCut b ε ∧ D ε < r}
  have hs : S ∈ 𝓝[>] (0:ℝ) := (eventually_good_cut hb).and (hd.eventually (gt_mem_nhds hr))
  refine ⟨u '' S,image_mem_map hs,?_⟩
  rintro _ ⟨ε,hε,rfl⟩ _ ⟨δ,hδ,rfl⟩
  rcases le_total δ ε with hl|hl
  · exact (he _ _ hε.1 hδ.1 hl).trans_lt hε.2
  rw [dist_comm]
  exact (he _ _ hδ.1 hε.1 hl).trans_lt hδ.2

end FengWangKac.Boltzmann
