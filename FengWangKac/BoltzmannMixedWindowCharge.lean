import FengWangKac.BoltzmannMixedWindowActive

/-! # A mixed endpoint duration bound for every successful level selection -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace MixedWindow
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
open LossWindow CriticalWindow
variable {p₁ q₁ w₀ ε₁ ε₂ κ₀ η₀ η₁ : ℝ}

theorem contribution (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hr : ∀ y ≥ 0, Ready (u y) γ R)
    (ha : 0 < BalanceTail.exponent γ Q) (hk : Prices γ Q (Fisher.information f) K)
    (h : Choice b ν₀ l R (8*K) P Q L δ)
    (hP : 0 < P) (he : P*(3+γ+ν₀) = 3) (hX : 1 ≤ X) (hM : 1 ≤ M)
    (hz : z = X*M^(P-Q)) (hB : B = frequency γ Q X M)
    (hp : 2 ≤ p₁) (hscale : q₁*ν₀ = p₁*(3+γ+ν₀)-3) (hstop : q₁*index γ ≤ 1)
    (hs : s = T-span b γ Q K/B) (hs₀ : 0 ≤ s)
    (hm : Miss u γ Q X K T (lagFactor b γ Q K/X^(index γ)) M)
    (hu : U ≤ s) (hg : C*B^(1/A) < M) :
    timeFactor b Q K < B*volume.real
      (events u U T p₁ q₁ (weight γ P q₁) A C (amount γ δ q₁ (densityFactor b γ Q K)) B) := by
  have hx := one_pos.trans_le hX
  have h₀ := one_pos.trans_le hM
  have hB' : 0 < B := hB.symm ▸ frequency_pos hx h₀ _ _
  have hi := subset (T := T) hl hs₀ hu hP he hp hscale hstop hx h₀ h.positive
    (factors b ha hk.positive).1 hz hB rfl hg
  refine (fraction hl hb hr ha hk h hP he hX hM hz hB hs hs₀ hm).trans_le ?_
  exact mul_le_mul_of_nonneg_left
    (measureReal_mono hi (measure_ne_top_of_subset inter_subset_left measure_Ioc_lt_top.ne)) hB'.le

theorem lower (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2)
    (ht : 0 < T) (hs : ¬ LocallyBounded u T)
    (hr : ∀ y ≥ 0, Ready (u y) γ R)
    (hq : 3 ≤ Q) (hQ : 3 < Q*(3+γ+ν₀)) (ha : 0 < BalanceTail.exponent γ Q)
    (hk : Prices γ Q (Fisher.information f) K)
    (h : Choice b ν₀ l R (8*K) P Q L δ)
    (hP : 0 < P) (he : P*(3+γ+ν₀) = 3)
    (hp : 2 ≤ p₁) (hscale : q₁*ν₀ = p₁*(3+γ+ν₀)-3) (hstop : q₁*index γ ≤ 1)
    (hu : U ∈ Ico (0:ℝ) T) (hC : 0 < C) :
    ∃ᶠ B : ℝ in atTop, timeFactor b Q K < B*volume.real
      (events u U T p₁ q₁ (weight γ P q₁) (-γ-2) C (amount γ δ q₁ (densityFactor b γ Q K)) B) := by
  obtain ⟨P₂⟩ := RightPeak.powers S.soft hb.exponent.1 rfl (by linarith only [hc])
  obtain ⟨G₀,_,hb'⟩ := cubic_start hl hq
  let H := lagFactor b γ Q K
  have hH : 0 < H := lagFactor_pos b ha hk.positive
  have ht' := sub_pos.mpr hu.2
  apply frequently_atTop.mpr
  intro N
  have hh := (grow S.soft ha N).and ((grow S.soft ha (span b γ Q K/(T-U))).and
    (LossWindow.escape hl hb P₂ ht.le hH hC Q))
  obtain ⟨m,hm⟩ := eventually_atTop.mp (hh.and (eventually_ge_atTop 1))
  have h₁ := (hm m le_rfl).2
  let X := G₀*m^(Q-3)
  have hx : 1 ≤ X := (hb' m h₁).1
  have hx' := one_pos.trans_le hx
  obtain ⟨M,hM,h₀⟩ := LossWindow.first hl hb hc ht hs hq hQ ha hk h₁ hx
    (by positivity : 0 < H/X^(index γ)) (hb' m h₁).2
  obtain ⟨⟨h₂,h₃,h₄⟩,hm'⟩ := hm M hM
  have hp' := one_pos.trans_le hm'
  let B := LossWindow.frequency γ Q X M
  have hB : 0 < B := frequency_pos hx' hp' _ _
  have h₅ : U ≤ T-span b γ Q K/B := by
    have hv : span b γ Q K/B ≤ T-U := (div_le_iff₀ hB).mpr
      (((div_le_iff₀ ht').mp (h₃ X hx)).trans_eq (mul_comm _ _))
    linarith only [hv]
  refine ⟨B,h₂ X hx,contribution hl hb hr ha hk h hP he hx hm' rfl rfl hp hscale hstop
    rfl (hu.1.trans h₅) h₀ h₅ ?_⟩
  obtain ⟨_,t,hy,hg,hf⟩ := h₀
  rw [current_edge hx' hp'] at hg
  exact (h₄ X hx' t ⟨hy.1,hy.2.le⟩ (by linarith only [hg]) hf).trans (half_lt_self hp')

end MixedWindow
end FengWangKac.Boltzmann.Continuation.Viscosity
