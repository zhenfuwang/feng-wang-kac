import FengWangKac.BoltzmannCappedLossBudget

/-! # Exponential comparison at a contact time with a capped potential budget -/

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

theorem exp_slope (hs : 0 ≤ s) (ht : t ∈ Ioc s T)
    (hd : HasDerivWithinAt H d (Ici 0) t)
    (hh : ∀ y ∈ Ico s t, H y < H t * exp (a*(y-t))) : H t * a ≤ d := by
  have he : HasDerivAt (fun y => H t * exp (a*(y-t))) (H t * a) t := by
    simpa only [sub_self,mul_zero,Real.exp_zero,one_mul,mul_one] using
      ((((hasDerivAt_id' t).sub_const t).const_mul a).exp.const_mul (H t))
  have hi := hd.sub he.hasDerivWithinAt
  refine sub_nonneg.mp (Backward.left_slope hs ht (hi.mono Icc_subset_Ici_self) ?_)
  intro y hy
  simp only [Pi.sub_apply,sub_self,mul_zero,Real.exp_zero,mul_one]
  exact sub_neg.mpr (hh y hy)

theorem Majorant.support (h : Majorant u γ M s T Z)
    (hr : 0 < r) (ht : t ∈ Ioc s T)
    (hj : H t = liftLevel b s r ε Z t * L)
    (ha : ∀ y ∈ Ico s t, H y < liftLevel b s r ε Z y * L)
    (hL : 0 < L) (hy : y ∈ Ico s t) (hk : K*(t-y) ≤ ∫ z in Ioc y t, Z z) :
    H y < H t * exp ((2*b.betaTwo*K+ε)*(y-t)) := by
  have hβ := b.second_pos
  have hp : 0 < liftLevel b s r ε Z y := by unfold liftLevel; positivity
  have hy' : y ∈ Icc s T := ⟨hy.1,hy.2.le.trans ht.2⟩
  refine (ha y hy).trans_le ?_
  rw [hj,h.step r hy' (Ioc_subset_Icc_self ht) hy.2.le,mul_right_comm _ _ L,
    mul_assoc,← Real.exp_add]
  apply le_mul_of_one_le_right (mul_pos hp hL).le
  apply Real.one_le_exp_iff.mpr
  linarith only [mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ 2*b.betaTwo)]

theorem Majorant.slope (h : Majorant u γ M s T Z)
    (hl : S.Limit φ u) (hs : 0 ≤ s) (ht : t ∈ Ioc s T)
    (hM : 0 < M) (hr : 0 < r) (hε : 0 < ε)
    (hd : HasDerivWithinAt H d (Ici 0) t)
    (hj : H t = liftLevel b s r ε Z t * L)
    (ha : ∀ y ∈ Ico s t, H y < liftLevel b s r ε Z y * L) (hL : 0 < L) :
    ∃ K ≥ (0:ℝ), Bound (u t) γ M K ∧ 2*b.betaTwo*K*H t < d := by
  have hp : 0 < H t := by rw [hj]; unfold liftLevel; positivity
  have hβ := b.second_pos
  have hc : 0 < 2*b.betaTwo*H t := by positivity
  let K := (d-ε*H t)/(2*b.betaTwo*H t)
  have he : 2*b.betaTwo*K*H t = d-ε*H t := by unfold K; field_simp
  have hh : Bound (u t) γ M K := by
    refine bound_of_above fun A hA => nearby hM hl hs ht.1 (fun y hy => ?_)
    by_contra! hw
    have hu := exp_slope (hs.trans hy.1) (show t ∈ Ioc y T from ⟨hy.2,ht.2⟩)
      (a := 2*b.betaTwo*A+ε) hd (fun z hz =>
        h.support hr ht hj ha hL ⟨hy.1.trans hz.1,hz.2⟩
          ((h.restrict (hy.1.trans hz.1) ht.2).cost hz.2
          fun x hx => hw x (Ioc_subset_Ioc_left hz.1 hx)))
    linarith only [he,hu,mul_lt_mul_of_pos_left hA hc]
  have hf := hl.density t (hs.trans ht.1.le)
  refine ⟨K,?_,hh,he.trans_lt (sub_lt_self _ (mul_pos hε hp))⟩
  exact (integral_nonneg (fun v => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
    (le_min (hf.nonneg v) hM.le))).trans (hh 0).le

end CappedLoss
end FengWangKac.Boltzmann.Continuation.Viscosity
