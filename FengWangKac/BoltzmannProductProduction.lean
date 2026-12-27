import FengWangKac.BoltzmannProductStatistic
import FengWangKac.BoltzmannSectorRate
import FengWangKac.BoltzmannLowLaw

/-! # A multiplicative entropy production bound with the particle normalization -/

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

variable {g' : Velocity → ℝ}

theorem production_of_average (hn : 2 ≤ n) (hf : PositiveDensity f)
    (he : ExchangeableDensity F) (hF : EntropyPair F (tensorDensity f))
    (hi : FiniteProduction W F f k)
    (h : (∫ V, F V * pairAverage (centered W f) V) ≤
       C * (1+∫ V, entropyDensity F (tensorDensity f) V)) :
    production W F f k ≤ C * (normalizedEntropy F (tensorDensity f)+(n:ℝ)⁻¹) := by
  rw [entropy_identity hn hf he hi]
  refine (add_le_of_nonpos_left (neg_nonpos.mpr (dissipation_nonneg hi hf hF.nonneg hn))).trans
    ((mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (n:ℝ)⁻¹)).trans_eq ?_)
  unfold normalizedEntropy
  ring

theorem product_production (hn : 2 ≤ n) (hf : PositiveDensity f) (hm : Measurable f)
    (he : ExchangeableDensity F) (hF : EntropyPair F (tensorDensity f))
    (hi : FiniteProduction W F f k) (hw : PairIntegrable W f)
    (hg : PowerWeight (hf.law : Measure Velocity) g' r A)
    (hj : Joint (ParticleFisher.law F) g' r A) (hC : 0 < C)
    (hb : ∀ v w, |centered W f (v,w)| ≤ C*g' v*g' w) :
    production W F f k ≤
      C * productConstant r A * (normalizedEntropy F (tensorDensity f)+(n:ℝ)⁻¹) := by
  apply production_of_average hn hf he hF hi
  rw [mul_assoc]
  exact product_average_le hn hf hF hg hj (centered_law hw hf hm) hC hb

theorem SectorLaw.product_production (hx : SectorLaw S x) (hs : Sector S R)
    (hn : 2 ≤ n) (hw : W.pair.Bounded L)
    (hf : PositiveDensity f) (hm : Measurable f) (hu : TwoGaussians f c D a B)
    (hg : PowerWeight (hf.law : Measure Velocity) g' r A)
    (hj : Joint (ParticleFisher.law x) g' r A) (hC : 0 < C)
    (hb : ∀ v w, |centered W f (v,w)| ≤ C*g' v*g' w) (k : Fin n) :
    production W x f k ≤
      C * productConstant r A * (normalizedEntropy x (tensorDensity f)+(n:ℝ)⁻¹) := by
  obtain ⟨d,M,hd⟩ := hx.band
  have hl := fun v (hv : ‖v‖ ≤ R) =>
    log_bound (hu.floor_pos R) (show f v ∈ Icc (gaussianFloor c B R) D from
      ⟨hu.local_floor hv,hu.upper_const v⟩)
  exact Boltzmann.product_production hn hf hm hx.symmetric (hs.entropy_pair hf hu hd hx.mass)
    (hs.finite_production hw hf hl hd k) (pairIntegrable_of_bounded hw hf.integrable)
    hg hj hC hb

end FengWangKac.Boltzmann
