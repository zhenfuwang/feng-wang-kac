import FengWangKac.BoltzmannAdditiveStatistic
import FengWangKac.BoltzmannProductProduction

/-! # Projecting additive excess bounds and estimating entropy production -/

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

open Sums

theorem projection_additive (hf : PositiveDensity f)
    (hg : Expected (hf.law : Measure Velocity) U A) (hC : 0 ≤ C)
    (he : ∀ v w, |excess W f (v,w)| ≤ C * (U v + U w)) (v : Velocity) :
    |projection W f v| ≤ C * (U v + A) := by
  rw [projection,← hf.integral_law (fun w => excess W f (v,w)),← Real.norm_eq_abs]
  have hh := ((Expected.const (hf.law : Measure Velocity) (U v)).add hg).scale hC
  refine (norm_integral_le_of_norm_le hh.integrable ?_).trans hh.le
  filter_upwards with w
  rw [Real.norm_eq_abs]
  exact he v w

theorem centered_additive (hf : PositiveDensity f)
    (hg : Expected (hf.law : Measure Velocity) U A) (hC : 0 ≤ C)
    (he : ∀ v w, |excess W f (v,w)| ≤ C * (U v + U w)) (v w : Velocity) :
    |centered W f (v,w)| ≤ 2*C*(U v+U w+A) := by
  have hu := projection_additive hf hg hC he
  rw [centered]
  refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add (he v w)
    (hu v))) (hu w)).trans_eq ?_)
  ring

theorem additive_production (hn : 2 ≤ n) (hf : PositiveDensity f) (hm : Measurable f)
    (he : ExchangeableDensity F) (hF : EntropyPair F (tensorDensity f))
    (hi : FiniteProduction W F f k) (hw : PairIntegrable W f)
    (hg : ExpWeight (hf.law : Measure Velocity) U a A) (hC : 0 < C)
    (hb : ∀ v w, |centered W f (v,w)| ≤ C*(U v+U w)) :
    production W F f k ≤
      C * additiveConstant a A * (normalizedEntropy F (tensorDensity f)+(n:ℝ)⁻¹) := by
  apply production_of_average hn hf he hF hi
  rw [mul_assoc]
  exact additive_average_le hn hf hF hg (centered_law hw hf hm) hC hb

theorem SectorLaw.additive_production (hx : SectorLaw S x) (hs : Sector S R)
    (hn : 2 ≤ n) (hw : W.pair.Bounded L)
    (hf : PositiveDensity f) (hm : Measurable f) (hu : TwoGaussians f c D r B)
    (hg : ExpWeight (hf.law : Measure Velocity) U a A) (hC : 0 < C)
    (hb : ∀ v w, |centered W f (v,w)| ≤ C*(U v+U w)) (k : Fin n) :
    production W x f k ≤
      C * additiveConstant a A * (normalizedEntropy x (tensorDensity f)+(n:ℝ)⁻¹) := by
  obtain ⟨d,M,hd⟩ := hx.band
  have hl := fun v (hv : ‖v‖ ≤ R) =>
    log_bound (hu.floor_pos R) (show f v ∈ Icc (gaussianFloor c B R) D from
      ⟨hu.local_floor hv,hu.upper_const v⟩)
  exact Boltzmann.additive_production hn hf hm hx.symmetric (hs.entropy_pair hf hu hd hx.mass)
    (hs.finite_production hw hf hl hd k) (pairIntegrable_of_bounded hw hf.integrable)
    hg hC hb

end FengWangKac.Boltzmann
