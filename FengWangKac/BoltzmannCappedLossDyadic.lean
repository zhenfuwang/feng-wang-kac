import FengWangKac.BoltzmannCappedLossGlobal
import FengWangKac.BoltzmannCriticalTracePressure

/-! # Capped potentials controlled by dyadic ball masses at the kinetic exponent -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace CappedLoss
open Superlevel
open Appendix.Regularized Fisher.LocalCap Comparison
open Superlevel (gate)
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {Z H : ℝ → ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y h j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}
variable {B₂ B₃ Bₙ H₀ C₀ L₀ D₀ U₀ K₀ K₁ K₂ m₀ ℓ a₀ a₁ a₂ δ₀ ρ₀ τ₁ μ₀ Λ₀ : ℝ}
variable {k p q : ℕ}
variable {R₀ R₁ C₁ d₀ d₁ z₀ z₁ Y₀ Y₁ P₀ P₁ N₀ N₁ b₀ b₁ t₁ : ℝ}
variable {T₀ T₁ t₂ ρ₁ C₂ κ : ℝ} {H₁ H₂ : ℝ → ℝ}

open LocalMass LocalMass.Interior LocalMass.Kato
open MassTime (radius_pos radius_one twice)
variable {P₂ : ℕ → ℝ → ℝ} {W₂ : ℕ → ℝ}

def cutoff (γ r : ℝ) := r^(-(γ+3))

theorem cutoff_pos (hr : 0 < r) (γ : ℝ) : 0 < cutoff γ r :=
  Real.rpow_pos_of_pos hr _

theorem from_pressure (hf : Density f) (hγ : VerySoft γ) (hr : 0 < r)
    (h : ∀ x, pressure f r (-γ) x ≤ K) :
    Bound f γ (cutoff γ r) (Morrey.price γ+K) := by
  intro x
  have hp := cutoff_pos hr γ
  have hm := hf.measurable
  have hk : 0 < -γ := by linarith only [hγ.2]
  have hh := (Morrey.scaled_price hγ hr).scale
    (show 0 ≤ cutoff γ r*r^γ by positivity)
  have he : cutoff γ r*r^γ * (r^3*Morrey.price γ) = Morrey.price γ := by
    unfold cutoff
    rw [← mul_assoc,← Real.rpow_natCast,← Real.rpow_add hr,← Real.rpow_add hr]
    norm_num
  rw [he] at hh
  have hx := expectedReflection hh x
  have hz : Expected volume (Interior.cut f x (-γ) r) K := ⟨cut_int hf hk hr x,h x⟩
  refine (hx.add hz).mono (by fun_prop)
    (fun v => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (le_min (hf.nonneg _) hp.le)) ?_
  intro v
  by_cases hv : ‖x-v‖ < r
  · rw [norm_sub_rev v]
    exact le_add_of_le_of_nonneg (Morrey.local_loss hr (min_le_right _ _) hv γ)
      (cut_nn hf _ _ _ _)
  have hu := le_of_not_gt hv
  rw [norm_sub_rev] at hu
  refine le_add_of_nonneg_of_le (mul_nonneg (by positivity) (localPower_nonneg _ _)) ?_
  rw [Interior.cut,neg_neg,max_eq_right hu,mul_comm (f v)]
  exact mul_le_mul_of_nonneg_left (min_le_left _ _) (Real.rpow_nonneg (norm_nonneg _) _)

def Mass (f : Velocity → ℝ) (γ : ℝ) (i : ℕ) (K : ℝ) : Prop :=
  ∀ x : Velocity, (∫ v in closedBall x (MassTime.radius i), f v) ≤ K*(MassTime.radius i)^(-γ)

theorem shells (hf : Density f) (hγ : VerySoft γ) (hh : ∀ i, Mass f γ i (W₂ i))
    (n : ℕ) (x : Velocity) :
    pressure f (MassTime.radius n) (-γ) x ≤ 1+2^(-γ)*(∑ i ∈ Finset.range n, W₂ i) := by
  have hk : 0 < -γ := by linarith only [hγ.2]
  induction n with
  | zero => simpa [MassTime.radius] using CriticalTrace.pressure_one hf hk x
  | succ n ih =>
    have hr := radius_pos (n+1)
    have hi := CriticalTrace.increment hf hk hr x
    rw [twice,neg_neg] at hi
    rw [Finset.sum_range_succ,mul_add,← add_assoc]
    refine hi.trans (add_le_add ih ((mul_le_mul_of_nonneg_left (hh n x)
      (Real.rpow_nonneg hr.le γ)).trans_eq ?_))
    rw [← twice n,Real.mul_rpow (by norm_num) hr.le,Real.rpow_neg hr.le]
    have hv := Real.rpow_pos_of_pos hr γ
    field_simp

def baseCost (γ : ℝ) := Morrey.price γ + 1

theorem base_pos (γ : ℝ) : 0 < baseCost γ :=
  add_pos_of_nonneg_of_pos (Morrey.price_nonneg _) one_pos

theorem from_mass (hf : Density f) (hγ : VerySoft γ) (hh : ∀ i, Mass f γ i (W₂ i))
    (n : ℕ) :
    Bound f γ (cutoff γ (MassTime.radius n)) (baseCost γ + 2^(-γ)*(∑ i ∈ Finset.range n, W₂ i)) := by
  rw [baseCost,add_assoc]
  exact from_pressure hf hγ (radius_pos n) (shells hf hγ hh n)

end CappedLoss
end FengWangKac.Boltzmann.Continuation.Viscosity
