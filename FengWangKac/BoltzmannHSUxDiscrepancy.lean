import FengWangKac.BoltzmannHSUxBackward
import FengWangKac.BoltzmannGeneratorBound
import FengWangKac.BoltzmannTensor
import FengWangKac.BoltzmannMasterTest
import FengWangKac.BoltzmannCloseProbability
import FengWangKac.BoltzmannProjection

/-! # Angular truncation error in backward testing of a product law -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology InnerProductSpace

namespace FengWangKac.Boltzmann.Continuation.Fluctuation
open Viscosity Viscosity.StrongLimit JointEntropyPair Sharp Sharp.Rosenthal Sums Appendix LongTime

variable {c C a A L B K M R U T t s d δ ε τ γ l D ν₀ κ η ρ θ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n m r k j : ℕ} {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {W W' : Rate} {V : Configuration n} {F G : Configuration n → ℝ}
variable {p : Pair} {x : Event} {Z : ℝ → ℝ}
variable {i j : Fin n} {z : State n}

def discrepancy (W W' : Rate) (f : Velocity → ℝ) :=
  ∫ x, ‖W x * Viscosity.difference f x - W' x * Viscosity.difference f x‖ ∂events

theorem discrepancy_nonneg (W W' : Rate) (f : Velocity → ℝ) :
    0 ≤ discrepancy W W' f := integral_nonneg fun _ => norm_nonneg _

theorem weighted_int (hi : PairIntegrable W f) :
    Integrable (fun x => W x * Viscosity.difference f x) events := by
  rw [PairIntegrable,pair_move] at hi
  exact W.pair.law_integrable.mp hi

theorem pair_gap (hi : PairIntegrable W f) (hj : PairIntegrable W' f) :
    (∫ p, ‖W.pair.generator (product f f) p - W'.pair.generator (product f f) p‖)
      ≤ discrepancy W W' f := by
  have ha := weighted_int hi
  have hb := weighted_int hj
  refine le_trans ?_ (Viscosity.projection_l1 (ha.sub hb))
  refine le_of_eq (integral_congr_ae ?_)
  filter_upwards [ha.prod_right_ae,hb.prod_right_ae] with p hp hp'
  simp only [Jump.generator,pair_move]
  rw [integral_sub hp hp']
  rfl

theorem step_int (hi : PairIntegrable W f) (hp : PositiveDensity f) (h : i ≠ j) :
    Integrable (Boltzmann.step W i j (tensorDensity f)) := by
  have hh := hi.generator.mul_prod (remaining_integrable i j hp.integrable)
  rw [← Measure.volume_eq_prod] at hh
  refine ((separate_preserving h).integrable_comp_of_integrable hh).congr ?_
  filter_upwards with V
  simp only [Function.comp_apply,separate_fst,step_product W h]

theorem step_gap (hi : PairIntegrable W f) (hj : PairIntegrable W' f)
    (hp : PositiveDensity f) (h : i ≠ j) :
    (∫ V, ‖Boltzmann.step W i j (tensorDensity f) V - Boltzmann.step W' i j (tensorDensity f) V‖)
      ≤ discrepancy W W' f := by
  refine le_trans ?_ (pair_gap hi hj)
  rw [← integrate_pair h hp.mass (fun p =>
    ‖W.pair.generator (product f f) p - W'.pair.generator (product f f) p‖)]
  refine le_of_eq (integral_congr_ae ?_)
  filter_upwards with V
  rw [step_product W h,step_product W' h,← sub_mul,norm_mul,
    Real.norm_of_nonneg (show 0 ≤ remaining f (separate h V).2 from
      Finset.prod_nonneg fun _ _ => (hp.pos _).le)]

theorem tested_step_gap (hi : PairIntegrable W f) (hj : PairIntegrable W' f)
    (hp : PositiveDensity f) (h : i ≠ j) (hz : Subunit z) :
    ‖(∫ V, z V * Boltzmann.step W i j (tensorDensity f) V) - ∫ V, z V * Boltzmann.step W' i j (tensorDensity f) V‖
      ≤ discrepancy W W' f := by
  simp only [mul_comm (z _),← dist_eq_norm]
  exact (hz.contract (step_int hi hp h) (step_int hj hp h)).trans (step_gap hi hj hp h)

theorem tested_master (hi : PairIntegrable W f) (hp : PositiveDensity f) (hz : Subunit z) :
    (∫ V, z V * master W (tensorDensity f) V) = ((n:ℝ)-1)⁻¹ *
      pairs (fun i j => ∫ V, z V * Boltzmann.step W i j (tensorDensity f) V) :=
  pairing_formula W _ _ (fun _ _ h =>
    (step_int hi hp h).bdd_mul' (Lp.aestronglyMeasurable _) hz.bound)

theorem tested_master_gap (hi : PairIntegrable W f) (hj : PairIntegrable W' f)
    (hp : PositiveDensity f) (hn : 2 ≤ n) (hz : Subunit z) :
    |(∫ V, z V * master W (tensorDensity f) V) - ∫ V, z V * master W' (tensorDensity f) V|
      ≤ n * (discrepancy W W' f / 2) := by
  have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have he : 0 < (n:ℝ)-1 := by linarith
  rw [tested_master hi hp hz,tested_master hj hp hz,← mul_sub,← Boltzmann.pairs_sub,
    abs_mul,abs_of_pos (inv_pos.mpr he),← Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (pairs_norm
    (Q := fun _ _ => discrepancy W W' f) (fun i j h => tested_step_gap hi hj hp h.ne hz))
    (inv_pos.mpr he).le).trans_eq ?_
  rw [constant_pairs,inv_mul_cancel_left₀ he.ne']

end FengWangKac.Boltzmann.Continuation.Fluctuation
