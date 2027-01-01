import FengWangKac.BoltzmannGradientSumKernel

/-! # A scale sum for the unaveraged truncated gradient potentials -/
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

def charges (f : Velocity → ℝ) (γ σ : ℝ) (X₀ : ℕ → Velocity) (n : ℕ) (v : Velocity) :=
  ∑ i ∈ Finset.range n, dy i^σ * GradientChaos.charge γ (dy i) f (X₀ i) v

theorem pointwise (hf : Density f) (hn : 0 < ν₀) (hp : 2+ν₀ < 2*p)
    (hu : 2*p < 3) (he : γ = -(2*p)) (X₀ : ℕ → Velocity) (n : ℕ) (v : Velocity) :
    charges f γ (2*p-2-ν₀) X₀ n v ≤ stack f p ν₀ X₀ n v +
      ScaleSum.price p ν₀ * ScorePower.weakTarget 0 ν₀ f (canonical f) v := by
  let z := ‖weakScore f (canonical f) v‖
  have hz : 0 ≤ z := norm_nonneg _
  have h := Finset.sum_le_sum (s := Finset.range n) fun i _ =>
    kernel hf (by linarith : 1 < p) hu he ν₀ (X₀ i) v i
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at h
  refine h.trans (add_le_add le_rfl ?_)
  refine (mul_le_mul_of_nonneg_left (ScaleSum.sum_band hn hp hu hz n)
    (mul_nonneg (hf.nonneg _) hz)).trans_eq ?_
  rw [ScorePower.weakTarget,pow_zero,one_mul,Real.rpow_add_of_nonneg hz zero_le_one hn.le,
    Real.rpow_add_of_nonneg hz (by norm_num : (0:ℝ) ≤ 2) hn.le,Real.rpow_one,Real.rpow_two]
  unfold z
  ring

theorem charge_sum (hl : S.Limit φ u) (ht : 0 ≤ t) (hn : 0 < ν₀)
    (hp : 2+ν₀ < 2*p) (hu : 2*p < 3) (he : γ = -(2*p))
    (h₁ : ∀ X₀ n, Expected volume (stack (u t) p ν₀ X₀ n) B)
    (h₂ : Expected volume (ScorePower.physical 0 ν₀ u t) M) (X₀ : ℕ → Velocity) (n : ℕ) :
    (∑ i ∈ Finset.range n, dy i^(2*p-2-ν₀) * (∫ v, GradientChaos.charge γ (dy i) (u t) (X₀ i) v))
      ≤ B + ScaleSum.price p ν₀ * M := by
  have hi (i) : Integrable (fun v => dy i^(2*p-2-ν₀) *
      GradientChaos.charge γ (dy i) (u t) (X₀ i) v) :=
    (charge_bound hl ht (radius_pos i) _).integrable.const_mul _
  have hj := (h₁ X₀ n).add (h₂.scale (ScaleSum.price_pos hn hp hu).le)
  have h := (integral_mono (integrable_finset_sum _ fun i (_ : i ∈ Finset.range n) => hi i)
    hj.integrable (pointwise (hl.density _ ht) hn hp hu he X₀ n)).trans hj.le
  rw [integral_finset_sum _ (fun i _ => hi i)] at h
  simpa only [integral_const_mul] using h

theorem choose_center (γ : ℝ) (f : Velocity → ℝ) (i : ℕ) :
    ∃ x, GradientChaos.price γ (dy i) f ≤
      2 * (∫ v, GradientChaos.charge γ (dy i) f x v) := by
  by_contra! h
  have hh : GradientChaos.price γ (dy i) f ≤ GradientChaos.price γ (dy i) f/2 :=
    ciSup_le fun n => by linarith only [h (TopologicalSpace.denseSeq Velocity n)]
  have hn : 0 ≤ ∫ v, GradientChaos.charge γ (dy i) f (0:Velocity) v :=
    integral_nonneg (GradientChaos.nn γ (dy i) f (0:Velocity))
  linarith only [h 0,hh,hn]

end GradientSum
end FengWangKac.Boltzmann.Continuation.Viscosity
