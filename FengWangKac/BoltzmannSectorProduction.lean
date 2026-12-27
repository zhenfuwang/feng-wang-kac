import FengWangKac.BoltzmannEntropyIdentity
import FengWangKac.BoltzmannSectorRatio
import FengWangKac.BoltzmannFiniteFlux

/-! # Finite production and logarithmic testing on a bounded invariant set -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann

variable {n : ℕ} {i j : Fin n} {W W' : Rate} {L M : ℝ}
variable {F G : Configuration n → ℝ} {x y : State n} {t : ℝ}
variable {b : Angular} {γ ε δ : ℝ}
variable {f : Velocity → ℝ} {a C : ℝ}
variable {S : Set (Configuration n)} {d R : ℝ} {X Y : ℝ → State n}
  {U : ℝ → Configuration n → ℝ}
variable {u : ℝ → Velocity → ℝ} {A : Velocity → ℝ} {k : Fin n}

namespace Sector

theorem finite_production (hs : Sector S R) (hw : W.pair.Bounded L) (hf : PositiveDensity f)
    (hb : ∀ v, ‖v‖ ≤ R → |log (f v)| ≤ C) (hx : Band volume S d M F) (k : Fin n) :
    FiniteProduction W F f k := by
  have hr := hs.ratio_bound hf hb hx
  refine ⟨fun i j hij => ?_,bounded_mean hf hx.measurable hr k
    ((pairIntegrable_of_bounded hw hf.integrable).projection_integrable hf)⟩
  exact (Rate.bounded_particle hij hw).finite_terms
    (hx.memLp hs.measurable hs.finite) (hs.log_ratio_L2 hf hb hx) hx.nonneg
    (tensorDensity_pos hf.pos) (tensorDensity_integrable hf.integrable) (hs.support hx W hij) hr

theorem logarithmic_test (hs : Sector S R) (hn : 2 ≤ n) (hw : W.pair.Bounded L)
    (hf : PositiveDensity f) (hb : ∀ v, ‖v‖ ≤ R → |log (f v)| ≤ C)
    (hx : Band volume S d M x)
    (hy : ⇑y =ᵐ[volume] fun V => log (likelihood x (tensorDensity f) V)) :
    ⟪-(particleForm hn hw).op x,y⟫_ℝ =
      ((n:ℝ)-1)⁻¹ * pairs (logPair W x (tensorDensity f)) := by
  let g := fun V => log (likelihood x (tensorDensity f) V)
  have hl : MemLp g 2 := hs.log_ratio_L2 hf hb hx
  have he : y = hl.toLp g := Lp.ext (hy.trans hl.coeFn_toLp.symm)
  have hi (i j : Fin n) (h : i ≠ j) : Integrable (fun V => x V * step W i j g V) := by
    rw [step_eq W h]
    exact (Rate.bounded_particle h hw).integrable_test hl (Lp.memLp x)
  rw [he,inner_neg_left,particle_test hn hw x hl,neg_neg,pairing_formula W g _ hi]
  congr 1
  refine pairs_agree fun i j h => ?_
  rw [logPair_eq W _ _ h.ne,step_eq W h.ne]
  exact ((Rate.bounded_particle h.ne hw).log_integral (Lp.memLp x) hl hx.nonneg
    (tensorDensity_pos hf.pos) (hs.support hx W h.ne)).symm

theorem reference_test (hs : Sector S R) (hx : Band volume S d M x)
    (he : ExchangeableDensity x) (ha : Measurable A) (hb : ∀ v, ‖v‖ ≤ R → |A v| ≤ C)
    (hy : ⇑y =ᵐ[volume] localSum S A) (k : Fin n) :
    ⟪x,y⟫_ℝ = n * marginalMean x k A := by
  rw [pairing,← (sum_marginal he (hs.bounded_observable hx ha hb k)).2]
  refine integral_congr_ae ?_
  filter_upwards [hy,hx.bounds] with V hv hw
  by_cases h : V ∈ S
  · rw [hv,localSum,indicator_of_mem h]
  simp [hw.2 h]

end Sector
end FengWangKac.Boltzmann
