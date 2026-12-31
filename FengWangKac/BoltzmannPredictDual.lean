import FengWangKac.BoltzmannPredictTest

/-! # The defect of an independent pair tested on the physical particles -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Late
open Continuation Continuation.PairLimit
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {m : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n} {Z : ∀ n, ℝ → State n}
variable {seq : ℕ → Velocity → ℝ} {ι : Type*} {φ : ℕ → ℕ} {h : Velocity → ℝ}
variable {I J B' : ℝ}
variable {ρ : Velocity → ℝ} {q₁ : Velocity → ℝ} {q₂ H : Pair → ℝ}
variable {hf : PositiveDensity f} {hg : PositiveDensity g}
variable {E : Type*} [MeasurableSpace E] {π₀ : Measure E}
variable {D₀ : Jump π₀} {y : E → ℝ} {U : E × Direction → ℝ} {P : Event → ℝ}

theorem lift_bound (hP : Test P 1) (h : i ≠ j) (hi : Integrable F) :
    (∫ V, F V * angularTest P (extract i j V)) ≤ swing surfaceRate h F := by
  let J := surfaceRate.particle h
  have hk := Rate.bounded_particle h surfaceBound
  have hh := hP.lift i j
  have he := transfer_integral hk hi hh
  have hu : (∫ x, J.move F x * (P ∘ event i j) x ∂J.law) ≤ swing surfaceRate h F := by
    refine integral_mono (hh.int (hk.move hi)) (hk.move hi).abs fun x => ?_
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hh.bound x)
  rw [he] at hu
  simpa only [transfer,Rate.particle,surfaceRate,one_mul,Function.comp_apply,
    event_reversal,angularTest,Rate.pair] using hu

theorem defect_test (hm : Measurable ρ) (hi : Integrable ρ) :
    ∃ P : Event → ℝ, Test P 1 ∧
      Relaxation.defect ρ = ∫ p, product ρ ρ p * angularTest P p := by
  let y := product ρ ρ
  let J := surfaceRate.pair
  have hy : Integrable y := hi.mul_prod hi
  have hm' : Measurable y := (hm.comp measurable_fst).mul (hm.comp measurable_snd)
  have hm'' : Measurable (J.move y) :=
    (hm'.comp J.measurable_target).sub (hm'.comp measurable_fst)
  let P : Event → ℝ := fun z => if 0 ≤ J.move y z then 1 else -1
  have hp : Test P 1 := by
    refine ⟨Measurable.ite (measurableSet_le measurable_const hm'') measurable_const
      measurable_const,zero_le_one,fun z => ?_⟩
    unfold P
    split <;> simp
  refine ⟨P,hp,?_⟩
  have ht := transfer_integral surfaceBound hy hp
  have he (z : Event) : J.move y z * P z = Relaxation.discrepancy ρ z := by
    change J.move y z * P z = |J.move y z|
    unfold P
    split
    · next h => rw [abs_of_nonneg h,mul_one]
    · next h => rw [abs_of_neg (lt_of_not_ge h),mul_neg_one]
  have hl : J.law = events := by
    change events.withDensity (fun _ => ENNReal.ofReal 1) = _
    simp
  change (∫ z, J.move y z * P z ∂J.law) = _ at ht
  simp_rw [he,hl] at ht
  simpa only [Relaxation.defect,angularTest,Rate.pair,surfaceRate,one_mul,y] using ht

end Late
end FengWangKac.Boltzmann
