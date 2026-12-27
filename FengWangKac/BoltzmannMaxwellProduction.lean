import FengWangKac.BoltzmannMaxwellExcessWeight
import FengWangKac.BoltzmannProductProduction
import FengWangKac.BoltzmannDecayingBalance
import FengWangKac.BoltzmannHardReference

/-! # Uniform production estimate on all sufficiently large energy sectors -/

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
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m m' : ℝ → Measure Velocity} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}

def maxwellMoment (a τ δ r : ℝ) := 2*gaussianFactor (a+τ) (r*δ)

theorem MaxwellParameters.production_bound (h : MaxwellParameters a τ B' δ r)
    (hu : GaussianCurve u T c C D A) (hb : b.Cutoff)
    (hl : ∀ t, ∀ ht : t ∈ Icc 0 T, LaplaceBound ((hu.density t ht).law : Measure Velocity) (a+τ))
    (hn : 2 ≤ n) (hR : 1/2 ≤ Boltzmann.retained (lowEnergy R n) (tensorDensity (u 0))) (ht : t ∈ Icc 0 T)
    (hK : 0 < K) (he : ∀ v w, |Boltzmann.centered (full b 0) (u t) (v,w)| ≤
      K * energyWeight δ v * energyWeight δ w) (k : Fin n) :
    let y := (particleForm hn (maxwell_frequency hb)).flow t (hu.initial.portion R n)
    production (full b 0) y (u t) k ≤ K * productConstant r (maxwellMoment a τ δ r) *
      (normalizedEntropy y (tensorDensity (u t))+(n:ℝ)⁻¹) := by
  intro y
  have h₀ := left_mem_Icc.mpr hu.time
  have hw := maxwell_frequency hb
  have hs := lowEnergy_sector R n
  have hz := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) hR
  have hx : SectorLaw (lowEnergy R n) y :=
    (hu.initial.portion_law (hu.density _ h₀) (hu.bounds _ h₀) hz).flow hs hn hw ht.1
  haveI := particle_law_probability hx.integrable hx.nonneg hx.mass
  have hj : JointTransform (ParticleFisher.law y) 2 (a+τ) := by
    have hh := hu.initial.portion_transform (hu.density _ h₀) (hu.bounds _ h₀)
      (hl 0 h₀) (full_maxwell b) hn hw ht.1 hz
    intro Ξ
    refine (hh Ξ).trans (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le)
    rw [inv_le_iff_one_le_mul₀ hz]
    linarith only [hR]
  have hg := (hl t ht).weight h.weight h.power h.moment
  have hg' : PowerWeight ((hu.density t ht).law : Measure Velocity) (energyWeight δ) r
      (maxwellMoment a τ δ r) := by
    refine ⟨hg.power,hg.measurable,hg.one,hg.moment.trans ?_⟩
    unfold maxwellMoment
    linarith only [gaussianFactor_pos h.moment]
  exact hx.product_production hs hn hw (hu.density t ht) (hu.slice t) (hu.bounds t ht)
    hg' (hj.weight (by norm_num) h.weight h.power h.moment) hK he k

end FengWangKac.Boltzmann
