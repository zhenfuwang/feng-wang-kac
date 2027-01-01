import FengWangKac.BoltzmannCriticalWindowStep

/-! # Recovering strict spatial decay at the terminal slice from time means -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace CriticalWindow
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

namespace Setup
variable (h : Setup b u γ ν₀ l T R K P Q L δ H U X W₀ (Fisher.information f))
include h

theorem iterate (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D) (i : ℕ) :
    ∀ M > (0:ℝ), M ≤ 2^i → Layer u γ P Q X K T H M := by
  induction i with
  | zero => simpa only [pow_zero] using (fun M hM => h.small hl (M := M) hM)
  | succ i ih =>
    intro M hM hu
    rw [pow_succ] at hu
    exact h.step hl hb hM (ih _ (half_pos hM) ((div_le_iff₀ zero_lt_two).mpr hu))

theorem terminal (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D) (ht : 0 < T) :
    Decay (u T) Q X := by
  intro M hM
  obtain ⟨i,hi⟩ := pow_unbounded_of_one_lt M (by norm_num : (1:ℝ) < 2)
  have hz := h.iterate hl hb i M hM hi.le
  let s := max 0 (edge T γ P H M)
  have hs : 0 ≤ s := le_max_left _ _
  have he := h.delay
  have hs' : s < T := max_lt ht (sub_lt_self _ (by positivity))
  have hc : ContinuousOn (fun t => tail M (u t)) (Icc s T) :=
    continuity hl hs hM (Z := fun _ => M) continuousOn_const fun _ _ => le_rfl
  have hw : T ∈ closure (Ico s T) := by rw [closure_Ico hs'.ne]; exact right_mem_Icc.mpr hs'.le
  haveI : (𝓝[Ico s T] T).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hw
  have hu := (hc T (right_mem_Icc.mpr hs'.le)).mono Ico_subset_Icc_self
  refine le_of_tendsto hu ?_
  filter_upwards [self_mem_nhdsWithin] with t hy
  exact (hz t ⟨hs.trans hy.1,hy.2⟩ ((le_max_right _ _).trans hy.1)).1

theorem regular (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (ht : 0 < T)
    (hp : P < Q) : LocallyBounded u T := by
  have hh : 0 < 3+γ+ν₀ := by linarith only [S.soft.1,hb.exponent.1]
  exact (h.terminal hl hb ht).regular hl hb hc ht (h.pos.trans hp)
    (h.critical.symm.trans_lt (mul_lt_mul_of_pos_right hp hh))

end Setup

end CriticalWindow
end FengWangKac.Boltzmann.Continuation.Viscosity
