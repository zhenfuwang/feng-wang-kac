import FengWangKac.BoltzmannIntegralLossPrimitive

/-! # Collision loss at a first contact with a continuously moving level -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace IntegralLoss
open Superlevel
open Appendix.Regularized Fisher.LocalCap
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

theorem Ramp.positive (h : Ramp b γ u s T H) (ht : t ∈ Icc s T) :
    0 < H t := zero_lt_one.trans_le (h.range t ht).1

theorem Ramp.descent (h : Ramp b γ u s T H) (hl : S.Limit φ u)
    (hs : 0 ≤ s) (ht : s ≤ T) (hM : 0 < M) (hY : 0 < Y) (hX : 0 < X)
    (hh : tail (M*H s) (u s) ≤ X*(T-s)) (he : Y < tail (M*H T) (u T)) :
    ∃ t ∈ Ioc s T, Y ≤ tail (M*H t) (u t) ∧ ∃ K ≥ (0:ℝ), Bound (u t) γ K ∧
      Expected (full b γ).law (leak (M*H t) (u t)) (2*X) := by
  have hc : ContinuousOn (fun t => tail (M*H t) (u t)) (Icc s T) :=
    Superlevel.continuity hl hs hM (Z := fun y => M*H y)
      (continuousOn_const.mul h.continuous)
      fun y hy => le_mul_of_one_le_right hM.le (h.range y hy).1
  let W := fun t => Y + X*(T-t)
  have hz : Continuous W := by unfold W; fun_prop
  have ha : tail (M*H s) (u s) - W s < 0 := by unfold W; linarith only [hh,hY]
  have hb : 0 ≤ tail (M*H T) (u T) - W T := by simpa [W] using he.le
  obtain ⟨t,hτ,h₁,h₂⟩ := Backward.first_zero (hc.sub hz.continuousOn) ha hb ht
  have he' : tail (M*H t) (u t) = W t := sub_eq_zero.mp h₁
  have hY' : Y ≤ tail (M*H t) (u t) := he'.symm ▸ le_add_of_nonneg_right
    (mul_nonneg hX.le (sub_nonneg.mpr hτ.2))
  have hd : HasDerivAt W (-X) t := by
    simpa only [mul_neg,mul_one] using (((hasDerivAt_id' t).const_sub T).const_mul X).const_add Y
  have ht₀ := hs.trans hτ.1.le
  have hf := hl.density _ ht₀
  have ht' : t ∈ Icc s T := Ioc_subset_Icc_self hτ
  have hm := mul_pos hM (h.positive ht')
  have hv := volume_pos hf hm (hY.trans_le hY')
  have hj := (derivative hl ht₀ (M*H t) hf.measurable).sub hd.hasDerivWithinAt
  obtain ⟨K,hK,hw,hj'⟩ := h.slope hl hs hτ (mul_pos hM hv) hj (fun y hy => by
    simp only [Pi.sub_apply]
    rw [linear_exact hf hm,he']
    have hy' : y ∈ Icc s T := ⟨hy.1,hy.2.le.trans hτ.2⟩
    have hu := linear_upper hf (hl.density y (hs.trans hy.1)) hm (mul_pos hM (h.positive hy'))
    have ha' : tail (M*H y) (u y) < W y := sub_neg.mp (h₂ y hy)
    linarith only [ha',hu])
  refine ⟨t,hτ,hY',K,hK,hw,(pay_of_bound hf S.soft S.base.folded hm
    (hl.difference_integrable ht₀) hw hK).trans ?_⟩
  have hβ := b.second_pos
  have hg := mul_le_mul_of_nonneg_left (h.range t ht').2
    (by positivity : 0 ≤ 4*b.betaTwo*K*(M*Superlevel.size (M*H t) (u t)))
  linarith only [hg,hj']

end IntegralLoss
end FengWangKac.Boltzmann.Continuation.Viscosity
