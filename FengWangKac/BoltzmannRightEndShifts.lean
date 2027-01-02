import FengWangKac.BoltzmannRightEndLorentzGlobal
import FengWangKac.BoltzmannFisherRatePulse

/-! # Critical ball masses from square-root translations at dyadic radii -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace LocalMass.Kato.InteriorTrace
open Frozen Fisher.LocalCap

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {Q N₀ R₀' H₀ θ₀' ξ₀ V E E₀ F₁ G₀ U₀ : ℝ}
variable {j q θ₀ c₀ C₀ η₀ r₀ δ₀ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {L₀ A₁ J₀ Y₀ H₁ H₂ H₃ δ₁ : ℝ}
namespace RightEnd
open LocalMass.Interior CriticalBand Sharp.Rosenthal CapMass Partial
open MassTime (radius_pos radius_one twice)
variable {Z₁ : ℝ → ℝ} {k : ℕ} {A₂ A₃ K₁ α₁ V₀ : ℝ}

open LocalFisher LossWindow Appendix.Regularized

def Shifts (f : Velocity → ℝ) (r α Y : ℝ) :=
  ∀ x z : Velocity, ‖z‖ ≤ r →
    (∫ v in closedBall x r, squareGap f z v) ≤ Y*r^α

theorem choose_factor (ha : α < 3) :
    ∃ m : ℕ, 0 < m ∧ 2 ≤ (2:ℝ)^m ∧ 1024*((2:ℝ)^m)^α ≤ ((2:ℝ)^m)^3 := by
  have ht := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < (2:ℝ))
  obtain ⟨m,hm,hJ,h⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((ht.eventually (eventually_ge_atTop 2)).and
    (ht.eventually (large_cost (sub_pos.mpr ha) one_pos 1024)))).exists
  have hp : 0 < (2:ℝ)^m := by positivity
  rw [neg_sub,Real.rpow_sub hp,Real.rpow_ofNat,← mul_div_assoc,div_le_one (by positivity)] at h
  exact ⟨m,hm,hJ,h⟩

theorem from_shifts (ha : 0 < α) (ha' : α < 3) :
    ∃ C ≥ (1:ℝ), ∀ ⦃f : Velocity → ℝ⦄ ⦃Y : ℝ⦄ ⦃i : ℕ⦄,
      Density f → 1 ≤ Y → (∀ k ≤ i, Shifts f (MassTime.radius k) α Y) →
      CapMass.peak f (MassTime.radius i) ≤ C*Y*(MassTime.radius i)^α := by
  obtain ⟨m,hm,hJ,h⟩ := choose_factor ha'
  let J := (2:ℝ)^m
  have hJ' : 1 ≤ J := le_trans (by norm_num) hJ
  have hJ'' := one_pos.trans_le hJ'
  have ha₀ := Real.one_le_rpow hJ' ha.le
  have hC : 1 ≤ 8*J^α := by linarith only [ha₀]
  refine ⟨8*J^α,hC,?_⟩
  intro f Y i hf hY
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hsh
    have hr := radius_pos i
    have hy := one_pos.trans_le hY
    by_cases hi : i < m
    · have hh : 1 ≤ J*MassTime.radius i := by
        unfold J MassTime.radius
        rw [one_div,inv_pow,← div_eq_mul_inv,one_le_div (by positivity)]
        exact pow_le_pow_right₀ (by norm_num) hi.le
      have hr' := Real.one_le_rpow hh ha.le
      rw [Real.mul_rpow hJ''.le hr.le] at hr'
      refine (peak_unit hf hr).trans (hr'.trans ?_)
      have h₀ := Real.rpow_pos_of_pos hJ'' α
      exact mul_le_mul_of_nonneg_right
        ((show J^α ≤ 8*J^α by linarith).trans (le_mul_of_one_le_right (by positivity) hY))
          (Real.rpow_nonneg hr.le _)
    have he : J*MassTime.radius i = MassTime.radius (i-m) := by
      unfold J MassTime.radius
      conv_lhs => rhs; rw [show i = m+(i-m) by omega,pow_add]
      rw [← mul_assoc,← mul_pow,show (2:ℝ)*(1/2) = 1 by norm_num,one_pow,one_mul]
    have hi' : i-m < i := by omega
    have hh := ih _ hi' (fun k hk => hsh k (hk.trans hi'.le))
    have hs := hsh _ hi'.le
    rw [← he] at hh hs
    refine peak_le fun x => ?_
    by_contra! hx
    have hh' := FisherRate.jump_at_cap hf (by positivity : 0 < 8*J^α*Y) hr hJ h hh
      (x := x) (by linarith only [hx,CapMass.cap_nonneg hf (MassTime.radius i) x])
    obtain ⟨z,hz,hz'⟩ := hh'
    rw [one_mul,mul_div_cancel_left₀ _ (by positivity : 8*J^α ≠ 0)] at hz'
    exact hz'.not_ge (hs x z hz)

end RightEnd
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
