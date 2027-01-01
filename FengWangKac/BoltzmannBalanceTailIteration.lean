import FengWangKac.BoltzmannBalanceTailStep

/-! # Iterating the distribution estimate and closing the right endpoint -/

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

theorem Plan.iterate (h : Plan b u γ ν₀ l s T R B K P X V₀ (Fisher.information f) n)
    (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D) (i : ℕ) :
    ∀ M > (0:ℝ), M ≤ 2^i → Step u γ s T P X K M := by
  induction i with
  | zero => simpa only [pow_zero] using (fun M hM => h.base hl (M := M) hM)
  | succ i ih =>
    intro M hM hu
    rw [pow_succ] at hu
    exact h.step hl hb hM (ih _ (half_pos hM) ((div_le_iff₀ zero_lt_two).mpr hu))

theorem Plan.propagate (h : Plan b u γ ν₀ l s T R B K P X V₀ (Fisher.information f) n)
    (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D) (ht : t ∈ Icc s T) :
    Decay (u t) P X := by
  intro M hM
  obtain ⟨i,hi⟩ := pow_unbounded_of_one_lt M (by norm_num : (1:ℝ) < 2)
  exact (h.iterate hl hb i M hM hi.le t ht).1

theorem close (hl : S.Limit φ u) (hs : 0 ≤ s) (hT : s < T)
    (h : ∀ t ∈ Ico s T, Decay (u t) P X) : Decay (u T) P X := by
  intro M hM
  have hc : ContinuousOn (fun t => tail M (u t)) (Icc s T) :=
    continuity hl hs hM (Z := fun _ => M) continuousOn_const fun _ _ => le_rfl
  have he : T ∈ closure (Ico s T) := by rw [closure_Ico hT.ne]; exact right_mem_Icc.mpr hT.le
  haveI : (𝓝[Ico s T] T).NeBot := mem_closure_iff_nhdsWithin_neBot.mp he
  have hu := (hc T (right_mem_Icc.mpr hT.le)).mono Ico_subset_Icc_self
  refine le_of_tendsto hu ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact h t ht M hM

end BalanceTail
end FengWangKac.Boltzmann.Continuation.Viscosity
