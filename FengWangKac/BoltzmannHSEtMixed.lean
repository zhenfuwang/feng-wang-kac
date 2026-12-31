import FengWangKac.BoltzmannHSEtFields

/-! # Mixed increments with one differentiated direction -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Partial
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P Q N G Z V σ d₀ p q τ₀ η₀ : ℝ}
open Fisher.LocalCap

open Appendix.Regularized Decay
variable {c₀ A₀ Λ : ℝ}
open Viscosity Appendix.ClassicalUpgrade
open Appendix.ClassicalUpgrade.HigherOrder
namespace Smoothing

variable {ν₁ μ α₀ Λ₀ W H : ℝ} {β₁ : ℝ → ℝ}
variable {ξ ξ' y₀ y₁ y₂ : Velocity} {J : Spin}
open Appendix.ClassicalUpgrade.HigherOrder.Spacetime
variable {xs ys zs : List Velocity} {i j' n' : ℕ}
variable {g₁ g₂ : Velocity → ℝ} {i' k₀ k₁ n₀ n₁ : ℕ}
variable {k₂ k₃ : ℕ}
theorem mod_mixed (hf : ContDiff ℝ 1 f)
    (hg : ∀ y, ‖y‖ ≤ 1 → Mod d K (along y f))
    (hh : h ∈ Ioc (0:ℝ) 1) (hx : ‖ξ‖ ≤ h) :
    Mod d (K*h) (inc ξ f) := by
  obtain ⟨y,hy,rfl⟩ := unit_step hh.1 hx
  constructor
  · intro v
    obtain ⟨t,_,he⟩ := branch_mean hf hh.1 y [] v
    simp only [branch] at he
    rw [he,abs_mul,abs_of_pos hh.1,mul_comm K h]
    exact mul_le_mul_of_nonneg_left ((hg y hy).bound _) hh.1.le
  intro v z
  obtain ⟨t,_,he⟩ := branch_mean hf hh.1 y [z] v
  rw [branch,← branch_inc] at he
  simp only [branch] at he
  rw [he,abs_mul,abs_of_pos hh.1,mul_comm K h,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((hg y hy).step _ _) hh.1.le

theorem Family.mixed (H : Family n k₀ d R Z f) (hf : Fast f) (hd : Margin d)
    (hz : 1 ≤ Z) (hw : Fits xs 1) (hn : xs.length < n)
    (hh : h ∈ Ioc (0:ℝ) 1) (hx : ‖ξ‖ ≤ h) :
    Mod d (2*R*Z*h) (inc ξ (directions xs f)) := by
  apply mod_mixed (hf.dirs hw).c1 _ hh hx
  intro y hy
  rw [← last]
  exact H.smooth hd hz (last_fits.mpr ⟨hw,hy⟩) (by simpa using hn)

def radialConstant (γ₀ : ℝ) := spinBudget γ₀ 1 polynomialMass

theorem radial_nonneg (γ₀ : ℝ) : 0 ≤ radialConstant γ₀ :=
  spinBudget_nonneg zero_le_one polynomialMass_nonneg _

theorem spin_size (hf : Fast f) (hs : Size 8 M f) (hγ : VerySoft γ) (hγ₀ : VerySoft γ₀)
    (he : γ₀ ≤ γ) (v : Velocity) :
    Expected (spinLaw γ) (fun J => spinWeight J*|f (partner v J)|) (M*radialConstant γ₀) := by
  have hM := (abs_nonneg _).trans (hs.bound 0)
  refine ((spin_tail hγ hγ₀ he v).scale hM).mono ?_
    (fun J => mul_nonneg (zero_le_one.trans (spinWeight_one J)) (abs_nonneg _))
    (fun J => ?_)
  · have hc := hf.cont
    have hp : Continuous (partner v) := continuous_partner continuous_const continuous_id
    unfold spinWeight
    fun_prop
  exact (mul_le_mul_of_nonneg_left (hs _) (zero_le_one.trans (spinWeight_one J))).trans_eq
    (by ring)

theorem simple_error (hf : Fast f) (hg : Fast g) (hγ : VerySoft γ) (hγ₀ : VerySoft γ₀)
    (he : γ₀ ≤ γ) (hb : b.Folded) (hd : Margin d) (hw : Window b d W)
    (hm : Mod d K f) (hs : Size 8 M g) (v : Velocity) :
    2 * Decay.collision (full b γ) f g v ≤ 8*K*W*(M*radialConstant γ₀) := by
  obtain ⟨_,hf'⟩ := hf.second
  obtain ⟨_,hg'⟩ := hg.second
  exact (le_abs_self _).trans (mod_collision hf' hg' hb hγ hd hw hm
    (spin_size hg hs hγ hγ₀ he v))


end Smoothing

end FengWangKac.Boltzmann.Continuation.Partial
