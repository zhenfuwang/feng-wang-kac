import FengWangKac.BoltzmannSuperlevelPeak

/-! # A decreasing affine barrier for the integrated excess -/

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
variable {B₂ B₃ Bₙ H₀ C₀ L₀ D₀ U₀ K₀ K₁ K₂ m₀ ℓ a₀ a₁ a₂ δ₀ ρ₀ τ₁ μ₀ Λ₀ : ℝ}
variable {k p q : ℕ}
variable {R₀ R₁ C₁ d₀ d₁ z₀ z₁ Y₀ Y₁ P₀ P₁ N₀ N₁ b₀ b₁ t₁ : ℝ}

theorem lag (hf : Density f) (hL : 0 < L) (hM : L < M) :
    (M-L)*size M f ≤ tail L f := by
  unfold size tail
  rw [← integral_const_mul]
  refine integral_mono ((gate_int hf (hL.trans hM)).const_mul _) (excess_int hf hL.le)
    (fun v => ?_)
  change (M-L)*gate M f v ≤ _
  unfold gate
  split
  · next h =>
      rw [mul_one]
      exact (sub_le_sub_right h.le L).trans (le_max_left _ _)
  rw [mul_zero]
  exact excess_nn _ _ _

theorem tail_le_one (hf : Density f) (hM : 0 < M) : tail M f ≤ 1 :=
  (integral_mono (excess_int hf hM.le) hf.integrable
    (fun v => max_le (sub_le_self _ hM.le) (hf.nonneg v))).trans_eq hf.mass

theorem descent (hl : S.Limit φ u) (hs : 0 ≤ s) (ht : s ≤ T) (hM : 0 < M)
    (hY : 0 < Y) (hX : 0 < X) (hh : tail M (u s) ≤ X*(T-s))
    (he : Y < tail M (u T)) :
    ∃ t ∈ Ioc s T, Y ≤ tail M (u t) ∧
      -X ≤ applyGate M (u t) (flux b γ (u t)) := by
  have hc : ContinuousOn (fun t => tail M (u t)) (Icc s T) :=
    continuity hl hs hM (Z := fun _ => M) continuousOn_const fun _ _ => le_rfl
  let Z := fun t => Y + X*(T-t)
  have hz : Continuous Z := by unfold Z; fun_prop
  have ha : tail M (u s) - Z s < 0 := by unfold Z; linarith only [hh,hY]
  have hb : 0 ≤ tail M (u T) - Z T := by simpa [Z] using he.le
  obtain ⟨t,hτ,h₁,h₂⟩ := Backward.first_zero (hc.sub hz.continuousOn) ha hb ht
  have he' : tail M (u t) = Z t := sub_eq_zero.mp h₁
  refine ⟨t,hτ,he'.symm ▸ le_add_of_nonneg_right
    (mul_nonneg hX.le (sub_nonneg.mpr hτ.2)),?_⟩
  have hd : HasDerivAt Z (-X) t := by
    simpa only [mul_neg,mul_one] using (((hasDerivAt_id' t).const_sub T).const_mul X).const_add Y
  have ht₀ := hs.trans hτ.1.le
  have hf := hl.density _ ht₀
  have hj := (derivative hl ht₀ M hf.measurable).sub hd.hasDerivWithinAt
  have hy := Backward.left_slope hs hτ
    (hj.mono (show Icc (0:ℝ) T ⊆ Ici 0 from Icc_subset_Ici_self)) (by
      intro r hr
      simp only [Pi.sub_apply]
      rw [linear_exact hf hM,he']
      have hu := linear_upper hf (hl.density r (hs.trans hr.1)) hM hM
      have ha' : tail M (u r) < Z r := sub_neg.mp (h₂ r hr)
      linarith only [ha',hu])
  exact sub_nonneg.mp hy

end Superlevel
end FengWangKac.Boltzmann.Continuation.Viscosity
