import FengWangKac.BoltzmannBackwardRadial
import FengWangKac.BoltzmannHSUtStrong

/-! # Testing the strong time derivative by a localized velocity probe -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation.Backward
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α m r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n} {Z : ∀ n, ℝ → State n}
variable {seq : ℕ → Velocity → ℝ} {ι : Type*} {φ : ℕ → ℕ} {h : Velocity → ℝ}
open Viscosity Partial Partial.Smoothing
variable {P : Scheme b γ f} {times : ℕ → ℝ}
open Appendix Relaxation
variable {ξ y z : Velocity} {η κ ρ ν δ₀ U h₀ τ₀ : ℝ} {γ₀ γ₁ : ℝ}

def functional (hr : 0 < r) (ξ : Velocity) : Viscosity.Space →ₗ[ℝ] ℝ where
  toFun X := average X ξ r
  map_add' X Y := by
    unfold average
    rw [← integral_add (average_int hr (L1.integrable_coeFn X) ξ)
      (average_int hr (L1.integrable_coeFn Y) ξ)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add X Y] with v hv
    rw [hv,Pi.add_apply,mul_add]
  map_smul' c X := by
    unfold average
    rw [RingHom.id_apply,smul_eq_mul,← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul c X] with v hv
    rw [hv,Pi.smul_apply,smul_eq_mul,mul_left_comm]

def dual (hr : 0 < r) (ξ : Velocity) : Viscosity.Space →L[ℝ] ℝ :=
  (functional hr ξ).mkContinuous 1 fun X => by
    change ‖∫ v, probe ξ r v * X v‖ ≤ 1 * ‖X‖
    rw [one_mul,L1.norm_eq_integral_norm]
    refine (norm_integral_le_integral_norm _).trans (integral_mono
      (average_int hr (L1.integrable_coeFn X) ξ).norm (L1.integrable_coeFn X).norm ?_)
    intro v
    simp only [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (probe_norm_aux _)
  where
    probe_norm_aux (v : Velocity) : ‖probe ξ r v‖ ≤ 1 :=
      (Real.norm_of_nonneg (probe_pos _ _ _).le).trans_le (probe_le hr ξ v)

theorem dual_eq (hr : 0 < r) (ξ : Velocity) (hi : Integrable f) :
    dual hr ξ (embed f) = average f ξ r := by
  change average (embed f) ξ r = average f ξ r
  unfold average
  refine integral_congr_ae ?_
  filter_upwards [ae_embed hi] with v hv
  rw [hv]

theorem derivative (hP : P.Limit φ u) (ht : 0 ≤ t) (ξ : Velocity) (hr : 0 < r) :
    HasDerivWithinAt (fun τ => average (u τ) ξ r)
      (average (flux b γ (u t)) ξ r) (Ici 0) t := by
  have he := ((dual hr ξ).hasFDerivAt (x := embed (u t))).comp_hasDerivWithinAt t (StrongLimit.derivative hP ht)
  rw [dual_eq hr ξ (Viscosity.flux_integrable (hP.difference_integrable ht))] at he
  exact he.congr (fun s hs => (dual_eq hr ξ (hP.density s hs).integrable).symm)
    (dual_eq hr ξ (hP.density t ht).integrable).symm

end Continuation.Backward
end FengWangKac.Boltzmann
