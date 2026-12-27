import FengWangKac.SharpBalanceDrift
import FengWangKac.SharpFirstChain

/-! # The reference equation restores a full copy of the mean drift -/

noncomputable section
open MeasureTheory Real Finset
open scoped ContDiff InnerProductSpace
namespace FengWangKac.Sharp.Balance
open DualFlux

variable {N r : ℕ} {l L G H p M B D : ℝ} {f g ψ : Velocity → ℝ}
  {P R : Configuration N → ℝ} {A : Configuration N → Configuration N}
  {φ X Y : Velocity → Velocity}


theorem reference_identity (h : Frame l L G H p M r f P R A)
    (t : Observable P f g (First.phi g f) D)
    (hg : ContDiff ℝ ∞ g) (hf : ContDiff ℝ ∞ f)
    (hy : ∀ v, Y v = f v • (meanFlux f v + X v)) :
    let μ := (h.profile.toPositiveDensity.law : Measure Velocity)
    let φ := First.phi g f
    Integrable (fun v => drift μ f φ v * g v) →
    Integrable (fun v => ⟪φ v,X v⟫_ℝ * g v) →
    First.referenceRate Y (First.theta g f) =
      (∫ v, drift μ f φ v * g v) + (∫ v, ⟪φ v,X v⟫_ℝ * g v) := by
  intro μ φ hd hx
  have he (v) : ⟪gradient (First.theta g f) v,Y v⟫_ℝ =
      -(drift μ f φ v * g v + ⟪φ v,X v⟫_ℝ * g v) := by
    rw [hy,First.gradient_theta hg hf t.pos h.profile.pos,real_inner_smul_right,
      real_inner_smul_left,inner_add_right,drift_eq h]
    have hp := h.profile.pos v
    unfold φ
    field_simp
  simp_rw [First.referenceRate,he]
  rw [integral_neg,neg_neg,integral_add hd hx]

theorem scale_eq (hn : 1 ≤ N) : scale N = 1-1/(N:ℝ) := by
  have hp : (0:ℝ) < N := by exact_mod_cast hn
  rw [scale,Nat.cast_sub hn,Nat.cast_one,sub_div,div_self hp.ne']

theorem scale_bounds (hn : 2 ≤ N) : 1/2 ≤ scale N ∧ scale N ≤ 1 := by
  have hp : (2:ℝ) ≤ N := by exact_mod_cast hn
  rw [scale_eq (by omega)]
  exact ⟨le_sub_comm.mp (by linarith [one_div_le_one_div_of_le zero_lt_two hp]),
    sub_le_self _ (by positivity)⟩

end FengWangKac.Sharp.Balance
