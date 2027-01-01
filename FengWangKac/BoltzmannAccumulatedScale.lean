import FengWangKac.BoltzmannAccumulatedRoute
import FengWangKac.BoltzmannAccumulatedIntegral

/-! # Matching a dyadic radius to an exponentially growing height range -/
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

theorem grows (ha : 0 < a) : Tendsto (fun n : ℕ => a*n) atTop atTop :=
  tendsto_natCast_atTop_atTop.const_mul_atTop ha

theorem log_dy (n : ℕ) : log (dy n) = -log 2 * n := by
  rw [MassTime.radius,Real.log_pow,Real.log_div one_ne_zero (by norm_num),log_one]
  ring

theorem eventually_fine (hη : 0 < η) (hh : 0 < h) (hd : 0 < d) (ha : 0 < a)
    (he : 2*d*a = h*log 2) :
    ∀ᶠ n : ℕ in atTop, dy n ≤ rad η h ((exp (a*n))^d) := by
  filter_upwards [(grows (mul_pos hd ha)).eventually (eventually_ge_atTop (-log η))] with n hn
  refine (Real.log_le_log_iff (radius_pos n) (rad_pos hη (by positivity) _)).mp ?_
  rw [log_dy,rad,Real.log_rpow (by positivity),Real.log_div hη.ne' (by positivity),
    Real.log_rpow (Real.exp_pos _),Real.log_exp,one_div,← div_eq_inv_mul]
  rw [le_div_iff₀ hh]
  linarith only [hn,congrArg (fun z : ℝ => z*n) he]

theorem eventually_cheap (hK : 0 < K) (ha : 0 < a)
    (he : K * 2^(-γ) * ε = a/2) (T : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ z ≤ ε*n, K*(T+2^(-γ)*z) ≤ log (exp (a*n)) := by
  filter_upwards [(grows (half_pos ha)).eventually (eventually_ge_atTop (K*T))] with n hn
  intro z hz
  rw [Real.log_exp,mul_add,← mul_assoc]
  refine (add_le_add hn (mul_le_mul_of_nonneg_left hz (by positivity))).trans_eq ?_
  rw [← mul_assoc (K*_) ε,he]
  ring

def Sparse (u : ℝ → Velocity → ℝ) (γ j ν₀ T H ε : ℝ) : Prop :=
  ∃ᶠ n : ℕ in atTop, total u γ j ν₀ T H n ≤ ε*n

theorem Sparse.route (hl : S.Limit φ u) (hn : 0 < ν₀) (hj : 0 < j)
    (hT : 0 < T) (hH : 0 < H) (hη : 0 < η) (hh : 0 < h) (hd : 0 < d)
    (hK : 0 < K) (ha : 0 < a) (he : 2*d*a = h*log 2) (he' : K * 2^(-γ) * ε = a/2)
    (hs : Sparse u γ j ν₀ T (2*H) ε) : Route u γ j ν₀ T H h η d K := by
  have ht : Tendsto (fun n : ℕ => exp (a*n)) atTop atTop := tendsto_exp_atTop.comp (grows ha)
  apply ht.frequently
  apply (hs.and_eventually (((eventually_gt_atTop 0).and
    (eventually_fine hη hh hd ha he)).and (eventually_cheap hK ha he' T))).mono
  rintro n ⟨hz,⟨hn',hr⟩,hc⟩
  refine ⟨dy n,radius_pos n,major u γ j ν₀ T H n,hr,?_,
    (mul_le_mul_of_nonneg_left (integral_major hl hj hT.le hH n) hK.le).trans (hc _ hz)⟩
  cases n with
  | zero => exact (lt_irrefl _ hn').elim
  | succ n => exact covers hl hj hn hH T n

end Accumulated
end FengWangKac.Boltzmann.Continuation.Viscosity
