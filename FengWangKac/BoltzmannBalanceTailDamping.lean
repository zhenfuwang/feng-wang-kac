import FengWangKac.BoltzmannBalanceTailPayment

/-! # The angular escape term excludes an upward crossing of the excess bound -/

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

/-- One angular band is enough to prevent growth at the specified level. -/
def Dominates (b : Angular) (ν₀ l R B K P X M : ℝ) (n : ℕ) :=
  ∃ r > (0:ℝ), ∃ U ≥ (1:ℝ), 2*r ≤ π/2 ∧
    256*R*(2^P*X*M^(-P)) ≤ r^3 ∧
    (U^n)⁻¹*B ≤ X*M^(1-P)/2 ∧
    2*retention R U*(4*b.betaTwo*K*(2^P+1)) < bandCost l 1 ν₀*(r⁻¹)^ν₀/2

theorem Dominates.negative (h : Dominates b ν₀ l R B K P X M n)
    (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D) (ht : 0 ≤ t)
    (hM : 0 < M) (hX : 0 < X) (hK : 0 < K)
    (ha : Control (u t) γ R Y) (hw : Expected volume (Relaxation.weight n (u t)) B)
    (hc : CappedLoss.Bound (u t) γ M K)
    (hh : tail (M/2) (u t) ≤ X*(M/2)^(1-P)) (he : tail M (u t) = X*M^(1-P)) :
    applyGate M (u t) (flux b γ (u t)) < 0 := by
  by_contra! hv
  obtain ⟨r,hr,U,hU,hr',hs,hu,hd⟩ := h
  have hp := pay hl ht hM hK hc hh he hv
  have hR := ha.radius
  have hs' := (mul_le_mul_of_nonneg_left (size_estimate ha.density hM hh)
    (by positivity : 0 ≤ 256*R)).trans hs
  have hz : 0 < X*M^(1-P) := by positivity
  have hf := ha.band_lower hb hM hr hr' hs' hU hw hp (half_pos hz)
    (by linarith only [he,hu])
  exact (mul_lt_mul_of_pos_right hd hz).not_ge (by linarith only [hf])

theorem contact (hl : S.Limit φ u) (hs : 0 ≤ s) (ht : s ≤ t) (hM : 0 < M)
    (hh : tail M (u s) < Y)
    (hd : ∀ y ∈ Ioc s t, tail M (u y) = Y → applyGate M (u y) (flux b γ (u y)) < 0) :
    tail M (u t) ≤ Y := by
  by_contra! he
  have hc : ContinuousOn (fun y => tail M (u y)) (Icc s t) :=
    continuity hl hs hM (Z := fun _ => M) continuousOn_const fun _ _ => le_rfl
  obtain ⟨y,hy,hy',hz⟩ := Backward.first_zero
    (hc.sub (continuousOn_const (c := Y))) (sub_neg.mpr hh) (sub_nonneg.mpr he.le) ht
  have he' := sub_eq_zero.mp hy'
  have hy₀ := hs.trans hy.1.le
  have hf := hl.density y hy₀
  have hj := derivative hl hy₀ M hf.measurable
  refine (hd y hy he').not_ge (Backward.left_slope hs hy
    (hj.mono (show Icc (0:ℝ) t ⊆ Ici 0 from Icc_subset_Ici_self)) ?_)
  intro r hr
  rw [linear_exact hf hM]
  have hu := linear_upper hf (hl.density _ (hs.trans hr.1)) hM hM
  linarith only [hu,sub_neg.mp (hz r hr),he']

end BalanceTail
end FengWangKac.Boltzmann.Continuation.Viscosity
