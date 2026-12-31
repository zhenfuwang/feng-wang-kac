import FengWangKac.BoltzmannHSUtRotation
import FengWangKac.BoltzmannHSLrAngular

/-! # Uniform quartic variation for every viscosity limit -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity.StrongLimit
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P N G Z V σ d₀ p q τ₀ η₀ : ℝ}
variable {t Λ I : ℝ} {X₀ : Spin}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
open Fisher Fisher.Temporal
def quartic (v : Velocity) := (1+‖v‖^2)^2

theorem quartic_nn (v : Velocity) : 0 ≤ quartic v := sq_nonneg _

theorem quartic_meas : Measurable quartic := by unfold quartic; fun_prop

def tested (f g : Velocity → ℝ) (x : Event) := |difference f x| * g (before x).1

theorem tested_meas (hf : Measurable f) (hg : Measurable g) :
    Measurable (tested f g) := (difference_meas hf).abs.mul (hg.comp measurable_fst.fst)

theorem tested_nn (f : Velocity → ℝ) (hg : ∀ v, 0 ≤ g v) (x : Event) :
    0 ≤ tested f g x := mul_nonneg (abs_nonneg _) (hg _)

theorem quartic_bound (h : S.Limit φ u) :
    ∃ K > (0:ℝ), ∀ t ≥ 0, Expected (full b γ).law (tested (u t) quartic) K := by
  obtain ⟨M,_,hm⟩ := S.moments 8
  let J := fee γ (cubicCap f) (information f) M
  let P := (J+J)*ClassicalUpgrade.moment b
  refine ⟨|P|+1,by positivity,fun t ht => Expected.trans ?_
    (show P ≤ |P|+1 by linarith [le_abs_self P])⟩
  apply orbit_expected S.base γ (h.density t ht).measurable quartic_meas quartic_nn
  intro s _
  have hw := ((h.varying ht).orbital γ s).abs_test (quartic_meas.comp measurable_snd)
  apply hw.expect (fun z => mul_nonneg (abs_nonneg _) (quartic_nn _))
    (fun n z => mul_nonneg (abs_nonneg _) (quartic_nn _))
  intro n
  obtain ⟨_,_,_,_,_,h₀⟩ := S.slice (φ n) ht
  simp_rw [orbitChange_eq]
  exact weighted_variation h₀ S.soft (S.cubic _ ht) (S.information _ ht)
    ⟨Relaxation.weight_int h₀ (by norm_num),hm _ _ ht⟩ s

end FengWangKac.Boltzmann.Continuation.Viscosity.StrongLimit
