import FengWangKac.BoltzmannBalanceTailGrowth
import FengWangKac.BoltzmannBalanceTailDistribution

/-! # An unweighted weak Lp test above the critical ball exponent -/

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

theorem of_weak (hf : Density f) (hP : 2 ≤ P) (hX : 1 ≤ X)
    (h : HighTail.Weak f P 1 X) : Decay f P (2*X) := by
  have hx := one_pos.trans_le hX
  intro M hM
  rcases le_total 1 M with hu|hu
  · exact integrate hf hM hP hx.le (fun L hL => h L (hu.trans hL))
  have he : 1 ≤ M^(1-P) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hM hu (by linarith)
  exact (tail_le_one hf hM).trans (one_le_mul_of_one_le_of_one_le (by linarith) he)

theorem of_regular (hf : Density f) (hm : ∀ᵐ v, f v ≤ M) (hP : 1 ≤ P) :
    HighTail.Weak f P 1 ((max 1 M)^(P-1)) := by
  intro L hL
  have hl := one_pos.trans_le hL
  by_cases he : M ≤ L
  · have hu := hm.mono fun _ hv => not_lt.mpr (hv.trans he)
    have hh : volume {v | L < f v} = 0 := by simpa only [not_not] using ae_iff.mp hu
    rw [HighTail.size_volume hf,Measure.real,hh,ENNReal.toReal_zero,mul_zero]
    positivity
  have hh : L * Superlevel.size L f ≤ 1 := by
    rw [Superlevel.size,← integral_const_mul]
    exact (integral_mono ((gate_int hf hl).const_mul _) hf.integrable
      (gate_low hf L)).trans_eq hf.mass
  calc
    _ = L^(P-1)*(L*Superlevel.size L f) := by
      rw [← mul_assoc,← Real.rpow_add_one hl.ne',sub_add_cancel]
    _ ≤ L^(P-1) := mul_le_of_le_one_right (by positivity) hh
    _ ≤ _ := Real.rpow_le_rpow hl.le ((le_of_not_ge he).trans (le_max_right _ _))
      (sub_nonneg.mpr hP)

theorem slice_iff (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (ht : 0 < t)
    (hP : 2 ≤ P) (hp : 3 < P*(3+γ+ν₀)) :
    (∃ X ≥ (1:ℝ), HighTail.Weak (u t) P 1 X) ↔ LocallyBounded u t := by
  constructor
  · rintro ⟨X,hX,h⟩
    exact (of_weak (hl.density t ht.le) hP hX h).regular hl hb hc ht (by linarith) hp
  rintro ⟨d,hd,M,_,hm⟩
  exact ⟨_,Real.one_le_rpow (le_max_left 1 M) (by linarith : 0 ≤ P-1),
    of_regular (hl.density t ht.le) (hm t (mem_ball_self hd)) (by linarith)⟩

end BalanceTail
end FengWangKac.Boltzmann.Continuation.Viscosity
