import FengWangKac.BoltzmannCenterTransfer

/-! # Identifying finite density entropy with measure-theoretic relative entropy -/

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
open Sums
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m m' : ℝ → Measure Velocity} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}

open InformationTheory

theorem particle_law_probability (hi : Integrable F) (hn : ∀ᵐ V ∂volume, 0 ≤ F V)
    (hm : ∫ V, F V = 1) : IsProbabilityMeasure (ParticleFisher.law F) := by
  constructor
  rw [ParticleFisher.law,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi hn,hm,ENNReal.ofReal_one]

theorem particle_law_ac (h : EntropyPair F G) : ParticleFisher.law F ≪ ParticleFisher.law G :=
  (withDensity_absolutelyContinuous _ _).trans
    (withDensity_absolutelyContinuous' h.integrable_right.aemeasurable.ennreal_ofReal
      (h.pos.mono fun _ hv => (ENNReal.ofReal_pos.mpr hv).ne'))

theorem particle_llr (h : EntropyPair F G) :
    llr (ParticleFisher.law F) (ParticleFisher.law G) =ᵐ[volume]
      fun V => log (F V / G V) := by
  haveI := ParticleFisher.finite_law h.integrable_left
  haveI := ParticleFisher.finite_law h.integrable_right
  filter_upwards [Measure.rnDeriv_mul_rnDeriv (κ := volume) (particle_law_ac h),
    Measure.rnDeriv_withDensity₀ volume h.integrable_left.aemeasurable.ennreal_ofReal,
    Measure.rnDeriv_withDensity₀ volume h.integrable_right.aemeasurable.ennreal_ofReal,
    h.nonneg,h.pos] with V he hf hg hn hp
  have e := congrArg ENNReal.toReal he
  rw [Pi.mul_apply,ENNReal.toReal_mul] at e
  change (ParticleFisher.law F).rnDeriv volume V = ENNReal.ofReal (F V) at hf
  change (ParticleFisher.law G).rnDeriv volume V = ENNReal.ofReal (G V) at hg
  rw [hf,hg,ENNReal.toReal_ofReal hn,ENNReal.toReal_ofReal hp.le] at e
  exact congrArg Real.log ((eq_div_iff hp.ne').mpr e)

theorem particle_kl (h : EntropyPair F G) :
    klDiv (ParticleFisher.law F) (ParticleFisher.law G) ≠ ∞ ∧
    (klDiv (ParticleFisher.law F) (ParticleFisher.law G)).toReal =
      ∫ V, entropyDensity F G V := by
  haveI := particle_law_probability h.integrable_left h.nonneg h.mass
  haveI := particle_law_probability h.integrable_right (h.pos.mono fun _ hv => hv.le) h.reference_mass
  have he := particle_llr h
  constructor
  · refine klDiv_ne_top_iff.mpr ⟨particle_law_ac h,?_⟩
    rw [ParticleFisher.law,integrable_withDensity_iff_integrable_smul₀'
      h.integrable_left.aemeasurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine h.integrable.congr ?_
    filter_upwards [he,h.nonneg] with V hV hv
    rw [ENNReal.toReal_ofReal hv,smul_eq_mul]
    exact congrArg (F V * ·) hV.symm
  rw [toReal_klDiv_of_measure_eq (particle_law_ac h) (by simp),
    ParticleFisher.integral_law h.integrable_left h.nonneg]
  refine integral_congr_ae ?_
  filter_upwards [he] with V hV
  rw [entropyDensity,mul_comm,hV]

end FengWangKac.Boltzmann
