import FengWangKac.BoltzmannHSEbdProfile

/-! # A positive compact probe with Lipschitz derivative -/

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

open scoped NNReal
variable {Q Y₀ V₀ R₁ N₀ : ℝ → ℝ} {k₀ : ℝ≥0} {α₀ ρ₁ δ₁ ε₁ η₀ a₁ b₀ b₁ : ℝ}


namespace Interior

theorem profile_lip_inside (ha : 0 ≤ a) (he : a ≤ c) (hc : c ≤ 1) :
    |profile a-profile c| ≤ 2*(c-a) := by
  have h₁ : 0 ≤ 1-c^2 := by nlinarith
  have h₂ : 0 ≤ 1-a^2 := by nlinarith
  rw [profile,profile,clip,clip,max_eq_left h₁,max_eq_left h₂,
    show (1-a^2)^2-(1-c^2)^2 = (c-a)*((a+c)*(2-a^2-c^2)) by ring,
    abs_of_nonneg (mul_nonneg (sub_nonneg.mpr he) (mul_nonneg (by linarith) (by linarith))),
    mul_comm (2:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr he)
  have h₃ : 2-a^2-c^2 ≤ 2*(2-a-c) := by nlinarith [sq_nonneg (1-a),sq_nonneg (1-c)]
  exact (mul_le_mul_of_nonneg_left h₃ (by linarith : 0 ≤ a+c)).trans
    (by nlinarith [sq_nonneg (1-a-c)])

theorem profile_lip_aux (ha : 0 ≤ a) (he : a ≤ c) :
    |profile a-profile c| ≤ 2*(c-a) := by
  rcases le_total c 1 with hc|hc
  · exact profile_lip_inside ha he hc
  rcases le_total 1 a with hu|hu
  · rw [profile_zero hu,profile_zero hc,sub_zero,abs_zero]
    linarith
  rw [profile_zero hc,← profile_zero (le_refl (1:ℝ))]
  exact (profile_lip_inside ha hu le_rfl).trans (by linarith)

theorem profile_lip (ha : 0 ≤ a) (hc : 0 ≤ c) :
    |profile a-profile c| ≤ 2*|a-c| := by
  rcases le_total a c with he|he
  · rw [abs_sub_comm a c,abs_of_nonneg (sub_nonneg.mpr he)]
    exact profile_lip_aux ha he
  rw [abs_sub_comm (profile a),abs_of_nonneg (sub_nonneg.mpr he)]
  exact profile_lip_aux hc he

def smooth (r : ℝ) (v : Velocity) := profile (‖v‖/r)

theorem smooth_zero (hr : 0 < r) (hv : r ≤ ‖v‖) : smooth r v = 0 :=
  profile_zero ((one_le_div hr).mpr hv)

theorem smooth_le (hr : 0 < r) (v : Velocity) : smooth r v ≤ 4 * cone r v :=
  profile_le (by positivity : 0 ≤ ‖v‖/r)

theorem smooth_lower (hr : 0 < r) (hv : 2*‖v‖ ≤ r) : 1/2 ≤ smooth r v :=
  profile_lower (by positivity : 0 ≤ ‖v‖/r) ((div_le_iff₀ hr).mpr (by linarith))

theorem smooth_mem (r : ℝ) (v : Velocity) : smooth r v ∈ Icc (0:ℝ) 1 :=
  profile_mem _

theorem smooth_probe (hr : 0 < r) : Probe r (smooth r) := by
  refine ⟨hr,fun v => ?_,fun v w => ?_,fun _ hv => smooth_zero hr (by linarith)⟩
  · rw [abs_of_nonneg (smooth_mem r _).1]
    exact (smooth_mem _ _).2
  refine le_trans (profile_lip (by positivity : 0 ≤ ‖v‖/r) (by positivity : 0 ≤ ‖w‖/r)) ?_
  rw [← sub_div,abs_div,abs_of_pos hr,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (abs_norm_sub_norm_le _ _) (by norm_num)) hr.le

end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
