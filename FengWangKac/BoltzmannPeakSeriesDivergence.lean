import FengWangKac.BoltzmannPeakSeriesPointwise

/-! # Summing the divergence estimates before integration -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace PeakSeries
open Appendix.Regularized LocalMass LocalMass.Interior LocalMass.Kato
open Fisher Fisher.LocalCap
open Higher (basis)
open LogPeak MassTime
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {H Z : ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y h j τ₀ s₀ t₀ : ℝ} {V : Spin} {F J : Event → ℝ}
variable {B₂ B₃ Bₙ H₀ C₀ L₀ D₀ U₀ K₀ K₁ K₂ m₀ ℓ a₀ a₁ a₂ δ₀ ρ₀ τ₁ μ₀ Λ₀ : ℝ}
variable {k : ℕ}
variable {R₀ R₁ C₁ d₀ d₁ z₀ Y₀ Y₁ P₀ P₁ N₀ N₁ b₀ b₁ t₁ : ℝ}
variable {T₀ T₁ t₂ ρ₁ C₂ κ : ℝ} {H₁ H₂ : ℝ → ℝ}
variable {r₀ R₂ p q G z₁ z₂ : ℝ} {X₀ : ℕ → Velocity} {V₀ : ℕ → ℝ}

open Fisher.Clipped (slack slack_pos)

def stack (f : Velocity → ℝ) (κ : ℝ) (X : ℕ → Velocity) (n : ℕ) (v : Velocity) :=
  ∑ i ∈ Finset.range n,
    (MassTime.radius i)^(κ-2) * Interior.cut f (X i) κ (MassTime.radius i) v

def total (f : Velocity → ℝ) (p : ℝ) (X : ℕ → Velocity) (n : ℕ) (v : Velocity) :=
  ∑ i ∈ Finset.range n,
    (MassTime.radius i)^(2*p-2) * totalFlux f p (MassTime.radius i) (X i) v

theorem total_expected (hf : LogSlice f c C a A L) (hp : 1 < p)
    (X : ℕ → Velocity) (n : ℕ) : Expected volume (total f p X n) 0 := by
  unfold total
  have h := Expected.sum (u := fun i v => (MassTime.radius i)^(2*p-2) *
    totalFlux f p (MassTime.radius i) (X i) v) (b := fun _ => 0)
    (Finset.range n) fun i _ => ((flux_integral hf hp (MassTime.radius_pos i) (X i)).scale
      (Real.rpow_nonneg (MassTime.radius_pos i).le (2*p-2))).trans (by simp)
  simpa only [Finset.sum_const_zero] using h

theorem stack_nn (hf : Density f) (κ : ℝ) (X : ℕ → Velocity) (n : ℕ) (v : Velocity) :
    0 ≤ stack f κ X n v :=
  Finset.sum_nonneg fun i _ => mul_nonneg (Real.rpow_nonneg (MassTime.radius_pos i).le _)
    (cut_nn hf _ _ _ _)

theorem stack_meas (hf : Density f) (κ : ℝ) (X : ℕ → Velocity) (n : ℕ) :
    Measurable (stack f κ X n) :=
  Finset.measurable_fun_sum _ fun _ _ => measurable_const.mul (cut_meas hf _ _ _)

theorem stack_cost (hf : LogSlice f c C a A L) (hp : 1 < p) (hu : 2*p < 3)
    (X : ℕ → Velocity) (n : ℕ) (v : Velocity) :
    3*slack p*stack f (2*p) X n v ≤
      2^p*(total f p X n v+3*price p*FisherAt f v) := by
  have h := Finset.sum_le_sum (s := Finset.range n) fun i _ =>
    pointwise hf hp hu (X i) v i
  simp only [← Finset.mul_sum,Finset.sum_add_distrib] at h
  refine h.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity))
  have hv := hf.density.pos v
  refine (mul_le_mul_of_nonneg_left (sum_envelope hp hu (norm_nonneg (logGradient f v)) n)
    (by positivity : 0 ≤ 3*f v*‖logGradient f v‖)).trans_eq ?_
  unfold FisherAt
  ring

def constant (p : ℝ) := (2:ℝ)^p*(3*price p)/(3*slack p)

theorem constant_pos (hp : 1 < p) (hu : 2*p < 3) : 0 < constant p := by
  have h₀ := price_pos hp hu
  have h₁ := slack_pos hu
  unfold constant
  positivity

theorem smooth (hf : LogSlice f c C a A L) (hp : 1 < p) (hu : 2*p < 3)
    (X : ℕ → Velocity) (n : ℕ) :
    Expected volume (stack f (2*p) X n) (constant p*information f) := by
  have h₀ := price_pos hp hu
  have h₁ := slack_pos hu
  have hi : Expected volume (FisherAt f) (information f) :=
    ⟨fisherAt_int hf,(fisherAt_integral hf).le⟩
  have h := ((total_expected hf hp X n).add (hi.scale (by positivity : 0 ≤ 3*price p))).scale
    (by positivity : 0 ≤ (2:ℝ)^p/(3*slack p))
  have hd : Density f := ⟨(Appendix.slice_c1 hf).continuous.measurable,fun v => (hf.density.pos v).le,
    hf.density.integrable,hf.density.mass⟩
  refine (h.trans (show _ ≤ constant p*information f from le_of_eq
    (by unfold constant; ring))).mono (stack_meas hd _ _ _) (stack_nn hd _ _ _) ?_
  intro v
  rw [div_mul_eq_mul_div,le_div_iff₀' (by positivity)]
  exact stack_cost hf hp hu X n v

end PeakSeries
end FengWangKac.Boltzmann.Continuation.Viscosity
