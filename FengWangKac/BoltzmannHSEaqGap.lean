import FengWangKac.BoltzmannHSEaqBlur

/-! # Cancellation of two neighboring probes under radial translation -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LocalMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}

variable {p q : Pair} {δ₀ R₀ C₀ C₁ κ₀ : ℝ}
open Fisher.LocalCap

variable {F₀ : Velocity → ℝ} {U : Frame}

theorem bump_move (hr : 0 < r) (hK : 1 ≤ K) (ht : K*r/4 ≤ t)
    (hh : ‖h‖ ≤ r) (z : Velocity) :
    |bump ‖z‖-bump ‖z+t⁻¹ • h‖| ≤ 8/K := by
  have hK' := zero_lt_one.trans_le hK
  have ht' : 0 < t := (show 0 < K*r/4 by positivity).trans_le ht
  refine (bump_lip _ _).trans ((mul_le_mul_of_nonneg_left
    (abs_norm_sub_norm_le _ _) (by norm_num : (0:ℝ) ≤ 2)).trans ?_)
  rw [show z-(z+t⁻¹ • h) = -(t⁻¹ • h) by abel,norm_neg,norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr ht'.le),inv_mul_eq_div,← mul_div_assoc,
    div_le_div_iff₀ ht' hK']
  linarith [mul_le_mul_of_nonneg_left hh hK'.le]

theorem blur_gap_value (hr : 0 < r) (hK : 1 ≤ K) (ht : K*r/4 ≤ t)
    (y z h : Velocity) :
    blur r t y z - blur r t (y-h) (z+t⁻¹ • h) =
      (bump ‖z‖-bump ‖z+t⁻¹ • h‖) * cone r (y+t • z) := by
  have ht' : 0 < t := (show 0 < K*r/4 by positivity).trans_le ht
  rw [blur,blur,smul_add,smul_inv_smul₀ ht'.ne',
    show y-h+(t • z+h)=y+t • z by abel,sub_mul]

theorem blur_gap (hr : 0 < r) (hK : 1 ≤ K) (ht : K*r/4 ≤ t)
    (hh : ‖h‖ ≤ r) (y : Velocity) :
    (∫ z, blur r t y z)-(∫ z, blur r t (y-h) z) ≤ blurCost / K^3 * (8/K) := by
  let E := closedBall (t⁻¹ • (-y)) (4/K)
  have hi : IntegrableOn (fun _ => 8/K) E := integrableOn_const measure_closedBall_lt_top.ne
  have hj := (blur_int hr (y-h) t).comp_add_right (t⁻¹ • h)
  rw [← integral_add_right_eq_self (blur r t (y-h)) (t⁻¹ • h),
    ← integral_sub (blur_int hr y t) hj]
  refine (integral_mono ((blur_int hr y t).sub hj)
    (hi.integrable_indicator measurableSet_closedBall) (fun z => ?_)).trans_eq ?_
  · dsimp only [Pi.sub_apply]
    rw [blur_gap_value hr hK ht]
    by_cases hz : z ∈ E
    · rw [indicator_of_mem hz]
      exact (le_abs_self _).trans ((abs_mul _ _).trans_le
        ((mul_le_of_le_one_right (abs_nonneg _) ((probe_cone hr).bound _)).trans
          (bump_move hr hK ht hh z)))
    rw [indicator_of_notMem hz,blur_inside hr hK ht y hz,mul_zero]
  rw [integral_indicator measurableSet_closedBall,setIntegral_const,smul_eq_mul]
  exact congrArg (· * (8/K)) (blur_volume hK _)

def average (ψ : Velocity → ℝ) (y : Velocity) (t : ℝ) :=
  ∫ z : Velocity, bump ‖z‖ * ψ (y+t • z)

theorem average_gap (hr : 0 < r) (t : ℝ) (y h : Velocity) :
    average (gap r h) y t = (∫ z, blur r t y z)-(∫ z, blur r t (y-h) z) := by
  rw [average,← integral_sub (blur_int hr y t) (blur_int hr (y-h) t)]
  apply integral_congr_ae
  filter_upwards with z
  rw [blur,blur,gap,add_sub_right_comm,mul_sub]

end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
