import FengWangKac.BoltzmannTiltDrift

/-! # Split the entropy flux and the expected generator on bounded observables -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal

namespace FengWangKac.Boltzmann

namespace Matching

variable {n : ℕ} {i j k l : Fin n}
variable {I J : Finset (Fin n)} {M M' : Finset (Fin n × Fin n)} {e e' : Fin n × Fin n}
variable {w v : Fin n × Fin n → ℝ} {p q r s t a b c C R D K L B : ℝ}
open Finset
variable {N m h₀ : ℕ} {u f g : Velocity → ℝ} {T H P Q : Pair → ℝ}
variable {X Y : Configuration n} {x y z : Velocity} {μ : Measure Velocity}
variable {M₀ d δ a₀ A τ ε B₀ : ℝ}
open Sums Sharp.Rosenthal
variable {M d₀ B₁ θ : ℝ} {F G : Configuration n → ℝ}

namespace Tilt
open Uniformization
variable {W W' W₀ : Rate} {γ ν₀ L₀ L₁ L₂ R₀ C₀ A₀ T₀ : ℝ} {β : ℝ → ℝ}
variable {V : Configuration n} {S : Set (Configuration n)}
variable {p₀ : Pair} {σ ω : Direction} {x₀ : State n}
variable {p₁ p₂ : Pair} {v₀ v₁ v₂ w₀ w₁ w₂ : Velocity} {b₀ : Angular}
variable {a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ d₁ d₂ d₃ : ℝ}

theorem flux_split (hz : Combination W₀ W W' 1 1)
    (hf : FiniteProduction W F f k) (hf' : FiniteProduction W' F f k) :
    flux W₀ F f = flux W F f + flux W' F f := by
  have he (i j : Fin n) (hij : i < j) : logPair W₀ F (tensorDensity f) i j =
      1 * logPair W F (tensorDensity f) i j + 1 * logPair W' F (tensorDensity f) i j := by
    rw [logPair_eq _ _ _ hij.ne,logPair_eq _ _ _ hij.ne,logPair_eq _ _ _ hij.ne]
    exact hz.particle_integral hij.ne ((W₀.particle hij.ne).logFlux F (tensorDensity f))
      (hf.pair i j hij.ne).logarithm (hf'.pair i j hij.ne).logarithm
  rw [flux,flux,flux,linear_pairs he,one_mul,one_mul,mul_add]

theorem master_split (hz : Combination W₀ W W' 1 1)
    (h₀ : W₀.pair.Bounded M₀) (hw : W.pair.Bounded L) (hu : W'.pair.Bounded D)
    (hi : Integrable F) (hg : Test G) :
    expectation F (master W₀ G) = expectation F (master W G) + expectation F (master W' G) := by
  obtain ⟨B,hB⟩ := hg.bound
  have ht {U : Rate} {a : ℝ} (h : U.pair.Bounded a) :=
    pairing_formula U G F (fun _ _ hij =>
      step_test_integrable h hi hg.meas.aestronglyMeasurable (C := B)
        (fun V => (Real.norm_eq_abs _).trans_le (hB V)) hij)
  have he (i j : Fin n) (hij : i < j) :
      (∫ V, F V * Boltzmann.step W₀ i j G V) =
      1 * (∫ V, F V * Boltzmann.step W i j G V) +
      1 * ∫ V, F V * Boltzmann.step W' i j G V := by
    have ha := (Rate.bounded_particle hij.ne h₀).corrected_move hi hg
    have hb := (Rate.bounded_particle hij.ne hw).corrected_move hi hg
    have hc := (Rate.bounded_particle hij.ne hu).corrected_move hi hg
    rw [step_eq _ hij.ne,step_eq _ hij.ne,step_eq _ hij.ne,
      ← Jump.test_generator ha,← Jump.test_generator hb,← Jump.test_generator hc]
    exact hz.particle_integral hij.ne (fun z => F z.1 * (W₀.particle hij.ne).move G z) hb hc
  unfold expectation
  rw [ht h₀,ht hw,ht hu,linear_pairs he,one_mul,one_mul,mul_add]

end Tilt

end Matching

end FengWangKac.Boltzmann
