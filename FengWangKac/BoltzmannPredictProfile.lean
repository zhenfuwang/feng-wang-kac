import FengWangKac.BoltzmannPredictDual

/-! # One-label entropy and the discrepancy of the product of two marginals -/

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

theorem single_law (h : Profile F hf q₁ q₂) (hm : Measurable f) :
    Viscosity.Density (singleDensity f q₁) :=
  ⟨hm.mul h.ma,h.single_nonneg,h.single_int,h.single_mass⟩

theorem single_entropy (h : Profile F hf q₁ q₂) :
    velocityEntropy (singleDensity f q₁) f = blockD F f 1 := by
  rw [← h.single,velocityEntropy,hf.integral_law]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  simp only [singleDensity,mul_div_cancel_left₀ _ (hf.pos v).ne']
  ring

theorem product_gap (h : Profile F hf q₁ q₂) :
    (∫ p, |product (singleDensity f q₁) (singleDensity f q₁) p - pairDensity f q₂ p|) ≤
      2*√(pairExcess F f) := by
  have hh := h.pair_variation
  rw [pairReference_integral] at hh
  refine le_trans (le_of_eq (integral_congr_ae (ae_of_all _ fun p => ?_))) hh
  conv_rhs => lhs; rw [← abs_of_pos (product_pos hf p)]
  rw [← abs_mul]
  simp only [product,singleDensity,pairDensity]
  ring_nf

theorem angular_compare (ht : Test H M) {P Q : Pair → ℝ}
    (hp : Integrable P) (hq : Integrable Q) :
    (∫ z, P z * H z) - (∫ z, Q z * H z) ≤ M*(∫ z, |P z - Q z|) := by
  rw [← integral_sub (ht.int hp) (ht.int hq),← integral_const_mul]
  refine integral_mono ((ht.int hp).sub (ht.int hq)) ((hp.sub hq).abs.const_mul _) fun z => ?_
  rw [← sub_mul]
  refine (le_abs_self _).trans ?_
  rw [abs_mul,mul_comm M]
  exact mul_le_mul_of_nonneg_left (ht.bound _) (abs_nonneg _)

theorem profile_defect (h : Profile F hf q₁ q₂) (hm : Measurable f) (hij : i ≠ j) :
    Relaxation.defect (singleDensity f q₁) ≤
      swing surfaceRate hij F + 4*surface.real univ*√(pairExcess F f) := by
  obtain ⟨P,hP,he⟩ := defect_test (single_law h hm).measurable h.single_int
  have ht := angular_test hP
  have hi : Integrable (product (singleDensity f q₁) (singleDensity f q₁)) :=
    h.single_int.mul_prod h.single_int
  have hh := (angular_compare ht hi h.pair_int).trans
    (mul_le_mul_of_nonneg_left (product_gap h) ht.nonneg)
  rw [← (h.pair_test hij ht.measurable).2] at hh
  rw [he]
  linarith only [hh,lift_bound hP hij h.particle.integrable_left]

end Late
end FengWangKac.Boltzmann
