import FengWangKac.BoltzmannSmearCauchy

/-! # A pointwise and locally time-uniform construction of the Maxwell density -/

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

def maxwellDensity (b : Angular) (a : ℝ) (μ : Measure Velocity) (t : ℝ) (v : Velocity) :=
  limUnder (𝓝[>] (0:ℝ)) (fun ε => wildDensity (angleCut b ε) a μ t v)

variable [IsProbabilityMeasure μ]

theorem wildDensity_max (b : Angular) (a : ℝ) (μ : Measure Velocity) (t : ℝ) :
    wildDensity b a μ (max t 0) = wildDensity b a μ t := by
  simp only [wildDensity,smearCurve,max_assoc,max_self]

theorem maxwellDensity_limit (h : LaplaceBound μ τ) (ha : 0 < a) (hb : b.Folded)
    (t : ℝ) (v : Velocity) :
    Tendsto (fun ε => wildDensity (angleCut b ε) a μ t v) (𝓝[>] (0:ℝ))
      (𝓝 (maxwellDensity b a μ t v)) := by
  apply tendsto_nhds_limUnder
  apply cauchy_map_iff_exists_tendsto.mp
  have hc := (densityCost_limit hb a τ).mul_const (max t 0)
  rw [zero_mul] at hc
  refine cut_cauchy hb hc ?_
  intro ε δ he hd hl
  rw [dist_eq_norm]
  simpa only [wildDensity_max] using h.density_cauchy ha he hd hl (le_max_right t 0) v

theorem maxwellDensity_zero (h : LaplaceBound μ τ) (ha : 0 < a) (hb : b.Folded) :
    maxwellDensity b a μ 0 = smear a μ := by
  funext v
  refine tendsto_nhds_unique (maxwellDensity_limit h ha hb 0 v) ?_
  simp only [wildDensity_zero]
  exact tendsto_const_nhds

theorem maxwellDensity_error (h : LaplaceBound μ τ) (ha : 0 < a) (he : GoodCut b ε)
    (t : ℝ) (v : Velocity) :
    ‖wildDensity (angleCut b ε) a μ t v - maxwellDensity b a μ t v‖ ≤
      densityCost a τ ε b * max t 0 := by
  refine le_of_tendsto (((maxwellDensity_limit h ha he.folded t v).const_sub _).norm) ?_
  filter_upwards [eventually_good_cut he.folded,Ioc_mem_nhdsGT he.range.1] with δ hd hl
  simpa only [wildDensity_max] using h.density_cauchy ha he hd hl.2 (le_max_right t 0) v

theorem maxwellDensity_uniform (h : LaplaceBound μ τ) (ha : 0 < a) (hb : b.Folded)
    (hT : 0 ≤ T) :
    TendstoUniformlyOn (fun ε => Function.uncurry (wildDensity (angleCut b ε) a μ))
      (Function.uncurry (maxwellDensity b a μ)) (𝓝[>] (0:ℝ))
      {z : ℝ × Velocity | z.1 ≤ T} := by
  have he := (densityCost_limit hb a τ).mul_const T
  rw [zero_mul] at he
  refine Metric.tendstoUniformlyOn_iff.mpr fun r hr => ?_
  filter_upwards [he.eventually (gt_mem_nhds hr),eventually_good_cut hb] with ε hε hc z hz
  rw [dist_comm,dist_eq_norm]
  exact (maxwellDensity_error h ha hc z.1 z.2).trans_lt (lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (max_le hz hT) (densityCost_nonneg ha h.nonnegative ε b)) hε)

theorem maxwellDensity_time (h : LaplaceBound μ τ) (ha : 0 < a) (hb : b.Folded)
    (v : Velocity) : Continuous (fun t => maxwellDensity b a μ t v) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  let T := max t 0+1
  have ht : t < T := lt_add_of_le_of_pos (le_max_left _ _) zero_lt_one
  have hT : 0 ≤ T := add_nonneg (le_max_right _ _) zero_le_one
  have hu : TendstoUniformlyOn (fun ε s => wildDensity (angleCut b ε) a μ s v)
      (fun s => maxwellDensity b a μ s v) (𝓝[>] (0:ℝ)) (Iic T) := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun r hr => ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp
      (maxwellDensity_uniform h ha hb hT) r hr] with ε he s hs
    exact he (s,v) hs
  refine ContinuousOn.continuousAt (hu.continuousOn ?_) (Iic_mem_nhds ht)
  filter_upwards [eventually_good_cut hb] with ε he
  exact ((wild_solution he.cutoff).smear_time ha v).continuousOn

theorem maxwellDensity_space (h : LaplaceBound μ τ) (ha : 0 < a) (hb : b.Folded)
    (t : ℝ) : Continuous (maxwellDensity b a μ t) := by
  have hu : TendstoUniformly (fun ε => wildDensity (angleCut b ε) a μ t)
      (maxwellDensity b a μ t) (𝓝[>] (0:ℝ)) := by
    refine Metric.tendstoUniformly_iff.mpr fun r hr => ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp
      (maxwellDensity_uniform h ha hb (le_max_right t 0)) r hr] with ε he v
    exact he (t,v) (le_max_left _ _)
  refine hu.continuous ?_
  filter_upwards [eventually_good_cut hb] with ε he
  haveI := wild_prob (μ := μ) he.cutoff (le_max_right t 0)
  exact smear_continuous ha

theorem maxwellDensity_measurable (h : LaplaceBound μ τ) (ha : 0 < a) (hb : b.Folded) :
    Measurable (Function.uncurry (maxwellDensity b a μ)) :=
  measurable_uncurry_of_continuous_of_measurable (maxwellDensity_time h ha hb)
    (fun t => (maxwellDensity_space h ha hb t).measurable)

end FengWangKac.Boltzmann
