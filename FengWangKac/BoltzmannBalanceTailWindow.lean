import FengWangKac.BoltzmannBalanceTailIteration
import FengWangKac.BoltzmannWeightedEndpointClosed

/-! # The distribution bound persists through the first possible singularity -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace BalanceTail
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

def Supply (u : ℝ → Velocity → ℝ) (γ R : ℝ) :=
  ∀ t > (0:ℝ), LocallyBounded u t → ∃ Y, Control (u t) γ R Y

theorem supply (hl : S.Limit φ u) : ∃ R > (0:ℝ), Supply u γ R := by
  obtain ⟨B₂,_,hh⟩ := hl.moment 2 (by decide)
  let C := 4*(B₂+Fisher.cubicCap f)
  let R := max C 1
  have hu : 1 ≤ R := le_max_right _ _
  have hr : C ≤ R^2 := (le_max_left _ _).trans (le_self_pow₀ hu (by decide))
  refine ⟨R,one_pos.trans_le hu,?_⟩
  rintro t ht ⟨d,hd,M,hM,hm⟩
  have hj : -γ < 3 := by linarith only [S.soft.1]
  have hf := hl.density t ht.le
  refine ⟨_,hf,S.soft,one_pos.trans_le hu,
    (CapMass.budget_pos (le_max_right (π*4/3*M) 1) hj).le,?_,_,_,hh _ ht.le,hl.cubic ht.le,hr⟩
  exact Superlevel.loss_bound hf S.soft hj
    (CapMass.of_bounded hf (hm t (mem_ball_self hd)) hM.le le_rfl)

structure Window (b : Angular) (u : ℝ → Velocity → ℝ)
    (γ ν₀ l R B K P X V₀ I : ℝ) (n : ℕ) : Prop where
  power : 3 ≤ P
  level : 1 ≤ X
  increasing : 0 < exponent γ P
  prices : Prices γ P I K
  high : Upper b γ ν₀ l R B K P X V₀ n
  localBounds : Supply u γ R
  moment : ∀ t ≥ 0, Expected volume (Relaxation.weight n (u t)) B

theorem Window.before (h : Window b u γ ν₀ l R B K P X V₀ (Fisher.information f) n)
    (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D) (hs : 0 < s) (ht : s ≤ t)
    (hi : Decay (u s) P (X/2^P)) (hd : t-s ≤ duration b γ P K X V₀)
    (hr : ∀ y ∈ Icc s t, LocallyBounded u y) : Decay (u t) P X := by
  have hz : Plan b u γ ν₀ l s t R B K P X V₀ (Fisher.information f) n :=
    ⟨h.power,h.level,h.increasing,h.prices,h.high,hs.le,hd,hi,
      fun y hy => h.localBounds _ (hs.trans_le hy.1) (hr y hy),
      fun y hy => h.moment _ (hs.le.trans hy.1)⟩
  exact hz.propagate hl hb (right_mem_Icc.mpr ht)

theorem Window.through (h : Window b u γ ν₀ l R B K P X V₀ (Fisher.information f) n)
    (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D) (hs : 0 < s) (ht : s < t)
    (hi : Decay (u s) P (X/2^P)) (hd : t-s ≤ duration b γ P K X V₀)
    (hr : ∀ y ∈ Ico s t, LocallyBounded u y) : Decay (u t) P X := by
  refine close hl hs.le ht (fun y hy => h.before hl hb hs hy.1 hi
    ((sub_le_sub_right hy.2.le _).trans hd) ?_)
  exact fun z hz => hr z ⟨hz.1,hz.2.trans_lt hy.2⟩

end BalanceTail
end FengWangKac.Boltzmann.Continuation.Viscosity
