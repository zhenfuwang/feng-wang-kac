import FengWangKac.BoltzmannSuperlevelContinuity
import FengWangKac.BoltzmannBackwardContact

/-! # Comparison of normalized excess at different times without a priori boundedness -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace Superlevel
open Appendix.Regularized Fisher.LocalCap Comparison
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {Z H : ℝ → ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y h j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}

/-- At a first upper contact, freeze the terminal superlevel set.
This removes any time regularity requirement on the level sets themselves. -/
theorem contact (hl : S.Limit φ u) (hs : 0 ≤ s) (ht : t ∈ Ioc s T)
    (hp : ∀ r ∈ Icc s t, 0 < Z r) (hd : HasDerivAt Z d t)
    (hK : 0 < K) (he : tail (Z t) (u t) = K * Z t)
    (h : ∀ r ∈ Ico s t, tail (Z r) (u r) < K * Z r) :
    d ≤ constant b γ (Fisher.information f) * (Z t)^(-2-γ) * Z t := by
  have ht' := hs.trans ht.1.le
  have h₀ := hl.density t ht'
  have h₁ := hp t (right_mem_Icc.mpr ht.1.le)
  let L := size (Z t) (u t) + K
  have hL : 0 < L := add_pos_of_nonneg_of_pos (size_nn _ _) hK
  have hh := (derivative hl ht' (Z t) h₀.measurable).sub
    (hd.mul_const L).hasDerivWithinAt
  have h₂ : applyGate (Z t) (u t) (u t) - Z t * L = 0 := by
    rw [linear_exact h₀ h₁,he]
    unfold L
    ring
  have hx := Backward.left_slope hs ht
    (hh.mono (show Icc (0:ℝ) T ⊆ Ici 0 from Icc_subset_Ici_self)) (by
      intro r hr
      simp only [Pi.sub_apply]
      rw [h₂]
      have hu := linear_upper h₀ (hl.density r (hs.trans hr.1)) h₁ (hp r ⟨hr.1,hr.2.le⟩)
      unfold L
      linarith only [hu,h r hr])
  have hw := evolution hl ht' h₁
  rw [he] at hw
  apply le_of_mul_le_mul_right _ hL
  refine le_trans (sub_nonneg.mp hx) (le_trans hw (le_of_eq ?_))
  unfold L
  ring

theorem comparison (hl : S.Limit φ u) (hs : 0 ≤ s) (ht : s ≤ T)
    (hr : 0 < r) (hZ : ContinuousOn Z (Icc s T)) (hz : ∀ y ∈ Icc s T, r ≤ Z y)
    (hd : ∀ y ∈ Ioc s T, ∃ d, HasDerivAt Z d y ∧
      constant b γ (Fisher.information f) * (Z y)^(-2-γ) * Z y < d) :
    tail (Z T) (u T) / Z T ≤ tail (Z s) (u s) / Z s := by
  have h₀ := hr.trans_le (hz s (left_mem_Icc.mpr ht))
  have h₁ := hr.trans_le (hz T (right_mem_Icc.mpr ht))
  by_contra! he
  obtain ⟨K,hK,hK'⟩ := exists_between he
  have hp := (div_nonneg (tail_nn _ _) h₀.le).trans_lt hK
  have ha := (continuity hl hs hr hZ hz).sub (continuousOn_const.mul hZ :
    ContinuousOn (fun y => K * Z y) (Icc s T))
  obtain ⟨t,hτ,h₃,h₄⟩ := Backward.first_zero ha
    (sub_neg.mpr ((div_lt_iff₀ h₀).mp hK))
    (sub_nonneg.mpr ((lt_div_iff₀ h₁).mp hK').le) ht
  obtain ⟨d,hd',hu⟩ := hd t hτ
  exact hu.not_ge (contact hl hs hτ (fun y hy =>
    hr.trans_le (hz y ⟨hy.1,hy.2.trans hτ.2⟩)) hd' hp
    (sub_eq_zero.mp h₃) (fun y hy => sub_neg.mp (h₄ y hy)))

end Superlevel
end FengWangKac.Boltzmann.Continuation.Viscosity
