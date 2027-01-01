import FengWangKac.BoltzmannAccumulatedShell

/-! # Uniform domination throughout the nested backward windows -/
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

def major (u : ℝ → Velocity → ℝ) (γ j ν₀ T H : ℝ) (n : ℕ) (t : ℝ) :=
  1+2^(-γ)*(∑ i ∈ Finset.range n, single u γ j ν₀ T H i t)

theorem major_cont (hl : S.Limit φ u) (hj : 0 < j) (n : ℕ) :
    Continuous (major u γ j ν₀ T H n) :=
  continuous_const.add (continuous_const.mul (continuous_finset_sum _ fun i _ =>
    single_cont hl hj i))

theorem major_nn (hl : S.Limit φ u) (hj : 0 < j) (n : ℕ) (t : ℝ) :
    0 ≤ major u γ j ν₀ T H n t :=
  add_nonneg zero_le_one (mul_nonneg (by positivity)
    (Finset.sum_nonneg fun i _ => single_nn hl hj i t))

theorem major_succ (n : ℕ) :
    major u γ j ν₀ T H (n+1) t =
      major u γ j ν₀ T H n t + 2^(-γ)*single u γ j ν₀ T H n t := by
  rw [major,major,Finset.sum_range_succ,mul_add,← add_assoc]

theorem Controls.mono (h : Controls f γ j r K) (hh : K ≤ B) : Controls f γ j r B :=
  ⟨fun x => (h.potential x).trans hh,fun x => (h.weighted x).trans hh⟩

theorem in_window (hn : 0 < ν₀) (hH : 0 < H) (hr : 0 < r)
    (ht : t ∈ Ioo (T-H*r^ν₀) T) (hs : r ≤ s) :
    t ∈ Ioo (T-H*s^ν₀) T :=
  ⟨lt_of_le_of_lt (sub_le_sub_left (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hr.le hs hn.le) hH.le) T) ht.1,ht.2⟩

theorem covers (hl : S.Limit φ u) (hj : 0 < j) (hn : 0 < ν₀) (hH : 0 < H)
    (T : ℝ) (n : ℕ) : Covers u γ j ν₀ T H (dy (n+1)) (major u γ j ν₀ T H (n+1)) := by
  induction n with
  | zero =>
    refine ⟨major_cont hl hj _,major_nn hl hj _,fun r hr t ht ht' => ?_⟩
    have hu : dy 0 = 1 := by simp [MassTime.radius]
    have he := in_window hn hH ((radius_pos _).trans_le hr.1) ht (hr.2.trans_eq hu.symm)
    rw [major_succ,single_eq hH ht' he.1.le]
    refine shell hl hj ht' ⟨hr.1,hr.2.trans_eq hu.symm⟩ (fun x => ?_) (major_nn hl hj _ _)
    simpa [major,hu] using CriticalTrace.pressure_one (hl.density _ ht')
      (by linarith only [S.soft.2] : 0 < -γ) x
  | succ n ih =>
    refine ⟨major_cont hl hj _,major_nn hl hj _,fun r hr t ht ht' => ?_⟩
    rw [major_succ]
    rcases le_total (dy (n+1)) r with hs | hs
    · exact (ih.bound _ ⟨hs,hr.2⟩ _ ht ht').mono
        (le_add_of_nonneg_right (mul_nonneg (by positivity) (single_nn hl hj _ _)))
    have he := in_window hn hH ((radius_pos _).trans_le hr.1) ht hs
    rw [single_eq hH ht' he.1.le]
    exact shell hl hj ht' ⟨hr.1,hs⟩
      (ih.bound _ ⟨le_rfl,radius_one _⟩ _ he ht').potential (major_nn hl hj _ _)

end Accumulated
end FengWangKac.Boltzmann.Continuation.Viscosity
