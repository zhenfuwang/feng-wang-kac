import FengWangKac.BoltzmannCappedLossSlope

/-! # Propagation of normalized excess with an integrable bound on a clipped potential -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace CappedLoss
open Superlevel
open Appendix.Regularized Fisher.LocalCap Comparison
open Superlevel (gate)
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {Z H : ℝ → ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y h j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}
variable {B₂ B₃ Bₙ H₀ C₀ L₀ D₀ U₀ K₀ K₁ K₂ m₀ ℓ a₀ a₁ a₂ δ₀ ρ₀ τ₁ μ₀ Λ₀ : ℝ}
variable {k p q : ℕ}
variable {R₀ R₁ C₁ d₀ d₁ z₀ z₁ Y₀ Y₁ P₀ P₁ N₀ N₁ b₀ b₁ t₁ : ℝ}
variable {T₀ T₁ t₂ ρ₁ C₂ κ : ℝ} {H₁ H₂ : ℝ → ℝ}

theorem Majorant.contact (h : Majorant u γ M s T Z) (hl : S.Limit φ u)
    (hs : 0 ≤ s) (ht : t ∈ Ioc s T) (hr : 0 < r) (hε : 0 < ε) (hK : 0 < K)
    (hH : H = liftLevel b s r ε Z) (hM : H t ≤ M)
    (he : tail (H t) (u t) = K * H t)
    (hh : ∀ y ∈ Ico s t, tail (H y) (u y) < K * H y) : False := by
  have hp (y) : 0 < H y := by rw [hH]; unfold liftLevel; positivity
  have ht' := hs.trans ht.1.le
  have hf := hl.density _ ht'
  let L := Superlevel.size (H t) (u t) + K
  have hL : 0 < L := add_pos_of_nonneg_of_pos (size_nn _ _) hK
  have hd := derivative hl ht' (H t) hf.measurable
  have hj : applyGate (H t) (u t) (u t) = H t * L := by
    rw [linear_exact hf (hp t),he]
    unfold L
    ring
  obtain ⟨A,hA,ha,hg⟩ := h.slope hl hs ht ((hp t).trans_le hM) hr hε hd
    (hj.trans (by rw [hH])) (fun y hy => by
      have hu := linear_upper hf (hl.density y (hs.trans hy.1)) (hp t) (hp y)
      rw [← hH]
      unfold L
      linarith only [hu,hh y hy]) hL
  have hu := estimate hf S.soft S.base.folded (hp t) hA (ha.lower hf (hp t) hM)
    (hl.difference_integrable ht')
  rw [linear_exact hf (hp t)] at hg
  exact hg.not_ge hu

theorem Majorant.comparison (h : Majorant u γ M s T Z) (hl : S.Limit φ u)
    (hs : 0 ≤ s) (ht : s ≤ T) (hr : 0 < r) (hε : 0 < ε)
    (hH : H = liftLevel b s r ε Z) (hM : H T ≤ M) :
    tail (H T) (u T) / H T ≤ tail r (u s) / r := by
  have hi : H s = r := by simp [hH,liftLevel]
  have hm : MonotoneOn H (Icc s T) := hH.symm ▸ h.mono hr hε b
  have hc : ContinuousOn H (Icc s T) := hH.symm ▸ h.continuous ht b r ε
  have hz (y) (hy : y ∈ Icc s T) : r ≤ H y :=
    hi.symm.trans_le (hm (left_mem_Icc.mpr ht) hy hy.1)
  have h₁ := hr.trans_le (hz T (right_mem_Icc.mpr ht))
  by_contra! he
  obtain ⟨K,hK,hK'⟩ := exists_between he
  have hp := (div_nonneg (tail_nn _ _) hr.le).trans_lt hK
  have ha := (Superlevel.continuity hl hs hr hc hz).sub (continuousOn_const.mul hc :
    ContinuousOn (fun y => K * H y) (Icc s T))
  rw [← hi] at hK
  obtain ⟨t,hτ,h₃,h₄⟩ := Backward.first_zero ha
    (sub_neg.mpr ((div_lt_iff₀ (hi.symm ▸ hr : 0 < H s)).mp hK))
    (sub_nonneg.mpr ((lt_div_iff₀ h₁).mp hK').le) ht
  exact h.contact hl hs hτ hr hε hp hH
    ((hm (Ioc_subset_Icc_self hτ) (right_mem_Icc.mpr ht) hτ.2).trans hM)
    (sub_eq_zero.mp h₃) (fun y hy => sub_neg.mp (h₄ y hy))

end CappedLoss
end FengWangKac.Boltzmann.Continuation.Viscosity
