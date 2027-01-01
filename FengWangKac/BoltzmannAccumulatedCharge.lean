import FengWangKac.BoltzmannAccumulatedContinuous

/-! # A continuous majorant for the cost in each backward time window -/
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

def charge (u : ℝ → Velocity → ℝ) (γ j : ℝ) (i : ℕ) (t : ℝ) :=
  MassTime.radius i ^ γ * peak (u (max 0 t)) j (MassTime.radius i)

theorem charge_nn (hl : S.Limit φ u) (hj : 0 < j) (i : ℕ) (t : ℝ) :
    0 ≤ charge u γ j i t := by
  have ht := le_max_left (0:ℝ) t
  have hx := bracket_pos (0:Velocity)
  have hm := mass_nn (hl.density _ ht) (MassTime.radius i) 0
  exact mul_nonneg (Real.rpow_nonneg (radius_pos i).le _)
    ((le_peak hj hl ht ⟨radius_pos i,radius_one i⟩ 0).trans' (by positivity))

theorem charge_cont (hl : S.Limit φ u) (hj : 0 < j) (i : ℕ) :
    Continuous (charge u γ j i) :=
  continuous_const.mul (continuous_peak hl hj ⟨radius_pos i,radius_one i⟩)

def ramp (T e t : ℝ) := max 0 (min 1 ((t-(T-2*e))/e))

theorem ramp_mem (T e t : ℝ) : ramp T e t ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem ramp_zero (he : 0 < e) (ht : t ≤ T-2*e) : ramp T e t = 0 :=
  max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr ht) he.le))

theorem ramp_one (he : 0 < e) (ht : T-e ≤ t) : ramp T e t = 1 := by
  rw [ramp,min_eq_left ((le_div_iff₀ he).mpr (by linarith)),max_eq_right zero_le_one]

def single (u : ℝ → Velocity → ℝ) (γ j ν₀ T H : ℝ) (i : ℕ) (t : ℝ) :=
  charge u γ j i t * ramp T (H*MassTime.radius i^ν₀) t

theorem single_nn (hl : S.Limit φ u) (hj : 0 < j) (i : ℕ) (t : ℝ) :
    0 ≤ single u γ j ν₀ T H i t :=
  mul_nonneg (charge_nn hl hj i t) (ramp_mem _ _ _).1

theorem single_cont (hl : S.Limit φ u) (hj : 0 < j) (i : ℕ) :
    Continuous (single u γ j ν₀ T H i) :=
  (charge_cont hl hj i).mul (show Continuous (ramp T (H*MassTime.radius i^ν₀)) by unfold ramp; fun_prop)

theorem single_eq (hH : 0 < H) (ht : 0 ≤ t) (h : T-H*MassTime.radius i^ν₀ ≤ t) :
    single u γ j ν₀ T H i t = MassTime.radius i^γ * peak (u t) j (MassTime.radius i) := by
  rw [single,charge,ramp_one (mul_pos hH (Real.rpow_pos_of_pos (radius_pos _) _)) h,
    max_eq_right ht,mul_one]

end Accumulated
end FengWangKac.Boltzmann.Continuation.Viscosity
