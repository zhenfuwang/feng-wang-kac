import FengWangKac.BoltzmannCriticalWindowGlobal

/-! # A first failing dyadic stage at any prescribed starting level -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LossWindow
open RightPeak Partial.Smoothing
open Superlevel
open Appendix.Regularized Fisher.LocalCap
open Comparison hiding remainder
open Superlevel (gate)
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {H Z : ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}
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
open CriticalTail
open HighTail (index index_mem)
variable {F₁ : ℝ → ℝ} {e W₂ D₂ a₃ X₁ H₃ ζ₀ : ℝ}
variable {J₀ J₁ H₄ H₅ M₀ ε₀ : ℝ}
open HighTail (Weak)

/-- The cap estimate still holds on the whole older time window. -/
def Miss (u : ℝ → Velocity → ℝ) (γ Q X K T H M : ℝ) : Prop :=
  Stage u γ Q X K T H (M/2) ∧
  ∃ t ∈ Ico (0:ℝ) T, edge T γ Q H M ≤ t ∧ X*M^(1-Q) < tail M (u t)

theorem upgrade (hl : S.Limit φ u) (hk : Prices γ Q (Fisher.information f) K)
    (hx : 1 ≤ X) (hM : 0 < M) (h₀ : Stage u γ Q X K T H (M/2))
    (ht : t ∈ Ico (0:ℝ) T) (he : edge T γ Q H (M/2) ≤ t) :
    CappedLoss.Bound (u t) γ M (BalanceTail.rate γ Q K X M) := by
  have hz := hk.double S.soft (hl.density t ht.1) (one_pos.trans_le hx) (half_pos hM)
    (h₀ t ht he).2 (h₀ t ht he).1
  rwa [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hz

theorem first (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (ht : 0 < T) (hs : ¬ LocallyBounded u T)
    (hq : 3 ≤ Q) (hQ : 3 < Q*(3+γ+ν₀)) (ha : 0 < BalanceTail.exponent γ Q)
    (hk : Prices γ Q (Fisher.information f) K)
    (hU : 1 ≤ U) (hX : 1 ≤ X) (hH : 0 < H)
    (hh : ∀ t ≥ 0, ∀ M ∈ Ioc (0:ℝ) U, tail M (u t) ≤ X*M^(1-Q)) :
    ∃ M ≥ U, Miss u γ Q X K T H M := by
  by_contra! h
  have h₁ (i : ℕ) : ∀ M > (0:ℝ), M ≤ 2^i → Stage u γ Q X K T H M := by
    induction i with
    | zero =>
      intro M hM hm t ht _
      rw [pow_zero] at hm
      exact ⟨hh t ht.1 M ⟨hM,hm.trans hU⟩,hk.small S.soft hq
        (hl.density t ht.1) (inverse_of_limit hl ht.1) hX hM hm⟩
    | succ i ih =>
      intro M hM hm t ht he
      rw [pow_succ] at hm
      have h₀ := ih _ (half_pos hM) ((div_le_iff₀ zero_lt_two).mpr hm)
      refine ⟨?_,upgrade hl hk hX hM h₀ ht ((edge_gap hM hH ha T).le.trans he)⟩
      rcases le_total M U with hu|hu
      · exact hh t ht.1 M ⟨hM,hu⟩
      exact le_of_not_gt fun hz => h M hu ⟨h₀,t,ht,he,hz⟩
  apply hs
  refine Decay.regular (P := Q) (X := X) ?_ hl hb hc ht (by linarith only [hq]) hQ
  intro M hM
  obtain ⟨i,hi⟩ := pow_unbounded_of_one_lt M (by norm_num : (1:ℝ) < 2)
  have hz := h₁ i M hM hi.le
  let s := max 0 (edge T γ Q H M)
  have hs : 0 ≤ s := le_max_left _ _
  have hs' : s < T := max_lt ht (sub_lt_self _ (by positivity))
  have hc : ContinuousOn (fun t => tail M (u t)) (Icc s T) :=
    continuity hl hs hM (Z := fun _ => M) continuousOn_const fun _ _ => le_rfl
  have hw : T ∈ closure (Ico s T) := by rw [closure_Ico hs'.ne]; exact right_mem_Icc.mpr hs'.le
  haveI : (𝓝[Ico s T] T).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hw
  have hu := (hc T (right_mem_Icc.mpr hs'.le)).mono Ico_subset_Icc_self
  refine le_of_tendsto hu ?_
  filter_upwards [self_mem_nhdsWithin] with t hy
  exact (hz t ⟨hs.trans hy.1,hy.2⟩ ((le_max_right _ _).trans hy.1)).1

end LossWindow
end FengWangKac.Boltzmann.Continuation.Viscosity
