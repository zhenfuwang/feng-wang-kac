import FengWangKac.BoltzmannAccumulatedScale

/-! # The first scale average criterion with constants independent of terminal time -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace Accumulated
open RightPeak Partial.Smoothing
open Superlevel
open Appendix.Regularized Fisher.LocalCap Comparison
open Superlevel (gate)
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {H Z : ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y h j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}
variable {B₂ B₃ Bₙ H₀ C₀ L₀ D₀ U₀ K₀ K₁ K₂ m₀ ℓ a₀ a₁ a₂ δ₀ ρ₀ τ₁ μ₀ Λ₀ : ℝ}
variable {k p q : ℕ}
variable {R₀ R₁ C₁ d₀ d₁ z₀ z₁ Y₀ Y₁ P₀ P₁ N₀ N₁ b₀ b₁ t₁ : ℝ}
variable {T₀ T₁ t₂ ρ₁ C₂ κ : ℝ} {H₁ H₂ : ℝ → ℝ}
variable {r₀ R₂ : ℝ} {P₂ : Powers γ ν₀ A}
open Partial
variable {θ p₀ c₀ d₂ L₁ : ℝ} {Z₀ : ℝ → ℝ}
variable {P Q W₀ G₀ F₀ D₁ A₀ V₀ a₀' k₀ k₁ e₀ e₁ R₃ Q₀ m₁ μ τ₂ ζ : ℝ}
open BalanceTail
variable {z₃ E₀ W₁ N₀ G₁ P₃ P₄ : ℝ}
open CriticalTail (Ready)
variable {J₁ : Spin} {j₁ : ℕ} {a₃ a₄ a₅ h₀ χ₀ ι E₁ N₂ : ℝ}
open WindowMass LocalMass.Interior LocalMass.Kato
variable {F₁ Z₂ : ℝ → ℝ} {e W₂ D₂ X₁ H₃ ζ₀ : ℝ}
open MassTime (radius_pos radius_one twice)

local notation "dy" => MassTime.radius

theorem first (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) :
    ∃ H > (0:ℝ), ∃ ε > (0:ℝ), ∀ T > (0:ℝ),
      Sparse u γ (3/ν₀) ν₀ T H ε → LocallyBounded u T := by
  obtain ⟨H,hH,η,hη,d,hd,K,hK,hh⟩ := regularity hl hb hc
  have hn := hb.exponent.1
  have hp : 0 < 3+γ+ν₀ := by linarith only [S.soft.1,hn]
  have he := Real.log_pos (by norm_num : (1:ℝ) < 2)
  let a := (3+γ+ν₀)*log 2/(2*d)
  have ha : 0 < a := div_pos (mul_pos hp he) (by positivity)
  refine ⟨2*H,by positivity,(a/2)/(K*2^(-γ)),by positivity,fun T ht hs => hh T ht ?_⟩
  exact hs.route hl hn (by positivity) ht hH hη hp hd hK ha
    (mul_div_cancel₀ _ (by positivity)) (mul_div_cancel₀ _ (by positivity))

theorem shift (i p : ℕ) : dy (p+i) = dy p*dy i := pow_add _ _ _

theorem shift_start (h : L * dy p^ν₀ ≤ H) (T : ℝ) (i : ℕ) :
    start ν₀ T H i ≤ start ν₀ T L (p+i) := by
  rw [start,start,shift,Real.mul_rpow (radius_pos _).le (radius_pos _).le,← mul_assoc]
  exact max_le_max le_rfl (sub_le_sub_left
    (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg (radius_pos _).le _)) _)

theorem shift_charge (hl : S.Limit φ u) (hj : 0 < j) (p i : ℕ) (t : ℝ) :
    charge u γ j (p+i) t ≤ dy p ^ γ * charge u γ j i t := by
  have hp := radius_pos p
  have hi := radius_pos i
  have he := peak_mono hl hj (le_max_left (0:ℝ) t) ⟨hi,radius_one i⟩
    (MassTime.radius_anti (Nat.le_add_left i p))
  rw [charge,charge,← mul_assoc]
  exact (mul_le_mul_of_nonneg_left he
    (Real.rpow_nonneg (radius_pos _).le γ)).trans_eq
    (by rw [shift,Real.mul_rpow hp.le hi.le])

theorem shift_cost (hl : S.Limit φ u) (hj : 0 < j) (ht : 0 ≤ T) (hL : 0 < L)
    (h : L * dy p^ν₀ ≤ H) (i : ℕ) :
    cost u γ j ν₀ T L (p+i) ≤ dy p ^ γ * cost u γ j ν₀ T H i := by
  have hc := charge_cont hl hj i
  have hh := (start_mem ht hL ν₀ (p+i)).2
  unfold cost
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (intervalIntegral.integral_mono_interval (shift_start h T i) hh le_rfl
      (.of_forall fun t => charge_nn hl hj i t) (hc.intervalIntegrable _ _))
    (Real.rpow_nonneg (radius_pos _).le γ))
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on hh
    ((charge_cont hl hj _).intervalIntegrable _ _) ((continuous_const.mul hc).intervalIntegrable _ _)
    (fun t _ => shift_charge hl hj p i t)

end Accumulated
end FengWangKac.Boltzmann.Continuation.Viscosity
