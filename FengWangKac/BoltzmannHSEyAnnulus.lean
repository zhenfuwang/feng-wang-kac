import FengWangKac.BoltzmannHSEyMass

/-! # Cubic cost of concentration across separated scales -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Critical
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}

variable {q : ℝ}

theorem ball_difference (hf : Integrable f) (v : Velocity) (h : r ≤ s) :
    (∫ w in closedBall v s \ closedBall v r, f w) =
      (∫ w in closedBall v s, f w) - ∫ w in closedBall v r, f w := by
  let S := closedBall v s
  let R := closedBall v r
  have he : R ⊆ S := closedBall_subset_closedBall h
  have hd : Disjoint (S \ R) R := disjoint_sdiff_left
  have hu : (S \ R) ∪ R = S := by
    ext x
    simp only [mem_union,mem_diff]
    exact ⟨fun hx => hx.elim And.left (fun h' => he h'),
      fun h' => or_iff_not_imp_right.mpr fun hn => ⟨h',hn⟩⟩
  exact eq_sub_iff_add_eq.mpr ((setIntegral_union hd measurableSet_closedBall
    hf.integrableOn hf.integrableOn).symm.trans (by rw [hu]))

theorem scale_parameters (hε : 0 < ε) (hL : 0 < L) (B : ℝ) :
    ∃ q ≥ (1:ℝ), ∃ κ > (0:ℝ), ∃ δ > (0:ℝ), B + geo L ≤ ε/3*q^2 ∧
      κ * geo L = ε/3 ∧ δ / κ^2 = ε/3 := by
  have hg := geo_pos hL
  let q := 1 + (|B| + geo L) / (ε/3)
  let κ := ε/3 / geo L
  have hq : 1 ≤ q := le_add_of_nonneg_right (by positivity)
  have hk : 0 < κ := by unfold κ; positivity
  refine ⟨q,hq,κ,hk,ε/3*κ^2,by positivity,?_,div_mul_cancel₀ _ hg.ne',
    mul_div_cancel_right₀ _ (by positivity)⟩
  apply le_trans (b := ε/3*q)
  · unfold q
    rw [mul_add,mul_one,mul_div_cancel₀ _ (by positivity)]
    linarith only [le_abs_self B,hε]
  exact mul_le_mul_of_nonneg_left (le_self_pow₀ hq (by decide)) (by positivity)

theorem annulus_growth (hf : PositiveDensity f)
    (hB : Expected volume (fun w => f w^3) B) (hL : 0 < L)
    (hq : 1 ≤ q) (hκ : 0 < κ) (h₁ : B + geo L ≤ ε/3*q^2)
    (h₂ : κ * geo L = ε/3) (h₃ : δ / κ^2 = ε/3) (hr : 0 < r)
    (h : ε * (q*r)^2 < ∫ w in closedBall v (L*(q*r)), f w) :
    (∫ w in closedBall v (L*r), f w^3) + δ ≤
      ∫ w in closedBall v (L*(q*r)), f w^3 := by
  have hqr := mul_pos (zero_lt_one.trans_le hq) hr
  have hs : L*r ≤ L*(q*r) := mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left hr.le hq) hL.le
  let S := closedBall v (L*(q*r)) \ closedBall v (L*r)
  have hi := mass_in_ball hf hB.integrable hL hqr hκ (v := v)
    (show S ⊆ _ from fun _ hx => hx.1)
  unfold S at hi
  rw [ball_difference hf.integrable _ hs,ball_difference hB.integrable _ hs,h₂] at hi
  have hh := (mass_upper hf hB hL hr v).trans (mul_le_mul_of_nonneg_right h₁ (sq_nonneg r))
  by_contra! hn
  have hc := mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr hn.le)
    (sq_nonneg (q*r/κ))
  rw [show (q*r/κ)^2 * δ = (q*r)^2 * (δ / κ^2) by ring,h₃] at hc
  linarith only [hi,hh,hc,h]

end FengWangKac.Boltzmann.Continuation.Critical
