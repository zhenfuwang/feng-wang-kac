import FengWangKac.BoltzmannGradientSumPotential

/-! # Passing the weighted sum of potential estimates to fixed times -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace GradientSum
open Appendix.Regularized Fisher Fisher.LocalCap Fisher.Clipped
open Higher (basis norm_basis)
open Comparison Comparison.GradientChaos
open Sharp.Sobolev hiding radius_pos
open LocalMass LocalMass.Interior
open LogPeak
open MassTime (radius_pos radius_one)
local notation "dy" => MassTime.radius

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i k j₀ : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {X Y H N Z G E Q p q θ c₀ A₀ R₀ L₀ j σ : ℝ}
variable {W : ℕ → ℝ} {X₀ : ℕ → Velocity} {Z₀ : ℝ → ℝ}
variable {μ : Measure ℝ} {a₀ a₁ a₂ a₃ a₄ : ℝ}
variable {G : Velocity → Velocity} {z : ℝ}

open PolynomialLimit WeightedEndpoint

def coeff (p ν₀ : ℝ) := (2:ℝ)^p*(3*ScaleSum.price p ν₀)/(3*slack p)

theorem stack_nn (hf : Density f) (p ν₀ : ℝ) (X₀ : ℕ → Velocity) (n : ℕ) (v : Velocity) :
    0 ≤ stack f p ν₀ X₀ n v :=
  Finset.sum_nonneg fun i _ => mul_nonneg (Real.rpow_nonneg (radius_pos i).le _) (cut_nn hf _ _ _ _)

theorem smooth (hf : LogSlice f c C a A L) (hn : 0 < ν₀)
    (hp : 2+ν₀ < 2*p) (hu : 2*p < 3) (hh : Expected volume (ScorePower.target 0 ν₀ f) M)
    (X₀ : ℕ → Velocity) (n : ℕ) :
    Expected volume (stack f p ν₀ X₀ n) (coeff p ν₀ * M) := by
  have h₀ := ScaleSum.price_pos hn hp hu
  have h₁ := slack_pos hu
  have h := ((mean_zero hf (by linarith : 1 < p) ν₀ X₀ n).add
    (hh.scale (by positivity : 0 ≤ 3*ScaleSum.price p ν₀))).scale
      (by positivity : 0 ≤ (2:ℝ)^p/(3*slack p))
  have hd : Density f := ⟨hf.continuous.measurable,fun v => (hf.density.pos v).le,
    hf.density.integrable,hf.density.mass⟩
  refine (h.trans (show _ ≤ coeff p ν₀*M from le_of_eq
    (by unfold coeff;ring))).mono ?_ (stack_nn hd _ _ _ _) ?_
  · exact Finset.measurable_fun_sum _ fun _ _ => measurable_const.mul (cut_meas hd _ _ _)
  intro v
  rw [div_mul_eq_mul_div,le_div_iff₀' (by positivity)]
  exact stack_bound hf hn hp hu X₀ n v

theorem limit (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hp : 2+ν₀ < 2*p) (hu : 2*p < 3) :
    ∃ R > (0:ℝ), ∀ t > 0, limitCost 21 S φ t ≠ ⊤ → ∀ X₀ n,
      Expected volume (stack (u t) p ν₀ X₀ n) (R*WeightedEndpoint.major 0 S φ t) := by
  obtain ⟨M,hM,h⟩ := ScorePower.frequent 0 S hb (by linarith)
  have hn := hb.exponent.1
  have h₀ := ScaleSum.price_pos hn hp hu
  have hh := slack_pos hu
  have hd : 0 < coeff p ν₀ := by unfold coeff;positivity
  refine ⟨coeff p ν₀ * M,by positivity,fun t ht hc X₀ n => ?_⟩
  have hi (i) : Density (S.path (φ i) t) := by
    obtain ⟨_,_,_,_,_,hf⟩ := S.slice (φ i) ht.le
    exact ⟨hf.continuous.measurable,fun v => (hf.density.pos v).le,
      hf.density.integrable,hf.density.mass⟩
  rw [mul_assoc]
  refine expected_frequently (V := fun i => stack (S.path (φ i) t) p ν₀ X₀ n)
    (fun i => integrable_finset_sum _ fun a _ =>
      (cut_int (hi i) (by linarith : 0 < 2*p) (radius_pos a) _).const_mul _)
    (fun i => ae_of_all _ (stack_nn (hi i) _ _ _ _)) ?_ ((h φ t ht hc).mono fun i he => ?_)
  · filter_upwards [hl.pointwise t ht.le] with v hv
    unfold stack Interior.cut
    exact tendsto_finset_sum _ fun i _ => (hv.mul_const _).const_mul _
  obtain ⟨_,_,_,_,_,hf⟩ := S.slice (φ i) ht.le
  exact (smooth hf hn hp hu he X₀ n).le

end GradientSum
end FengWangKac.Boltzmann.Continuation.Viscosity
