import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-!
# Cancellation along a diagonal path

One parameter belongs to the particle law. The other varies the test at
one third of the speed. Separate mean value theorems on a short rectangle
evaluate the common error term at two nearby points. Uniform continuity
on the full rectangle makes the resulting error arbitrarily small.
-/

noncomputable section
open Set Real

namespace FengWangKac.ShortMiddle

private theorem partition {f : ℝ → ℝ} {δ T C : ℝ} (hδ : 0 < δ) (hT : 0 ≤ T)
    (h : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ T → b-a ≤ δ →
      f a ≤ f b + C * (b-a)) : f 0 ≤ f T + C*T := by
  have step (n : ℕ) (b : ℝ) (hb : 0 ≤ b) (ht : b ≤ T) (hn : b ≤ n * δ) :
      f 0 ≤ f b + C * b := by
    induction n generalizing b with
    | zero =>
      simp only [Nat.cast_zero,zero_mul] at hn
      rw [hb.antisymm hn |>.symm,mul_zero,add_zero]
    | succ n ih =>
      rcases hb.eq_or_lt with he|hp
      · rw [← he,mul_zero,add_zero]
      rcases le_total b δ with h₁|h₁
      · simpa using h 0 b le_rfl hp ht (by simpa using h₁)
      have h₂ : b-δ ≤ n * δ := by push_cast at hn; linarith
      linarith only [ih (b-δ) (sub_nonneg.mpr h₁) (by linarith) h₂,
        h (b-δ) b (sub_nonneg.mpr h₁) (by linarith) ht (by linarith)]
  obtain ⟨n,hn⟩ := exists_nat_gt (T/δ)
  exact step n T hT le_rfl ((div_lt_iff₀ hδ).mp hn).le

private theorem slope {f q : ℝ → ℝ} {a b c d : ℝ}
    (h : ContinuousOn f (Icc c d))
    (h' : ∀ x ∈ Ioo c d, ∃ z, HasDerivAt f z x ∧ q x ≤ z)
    (ha : c ≤ a) (hab : a < b) (hb : b ≤ d) :
    ∃ x ∈ Ioo a b, q x * (b-a) ≤ f b - f a := by
  have hd (x) (hx : x ∈ Ioo a b) := h' x (Ioo_subset_Ioo ha hb hx)
  obtain ⟨x,hx,he⟩ := exists_deriv_eq_slope f hab (h.mono (Icc_subset_Icc ha hb))
    (fun x hx => (hd x hx).choose_spec.1.differentiableAt.differentiableWithinAt)
  obtain ⟨z,hz,hq⟩ := hd x hx
  rw [hz.deriv] at he
  exact ⟨x,hx,(le_div_iff₀ (sub_pos.mpr hab)).mp (hq.trans_eq he)⟩

theorem comparison {s C D : ℝ} (hs : 0 < s) (J Q : ℝ → ℝ → ℝ)
    (hq : ContinuousOn (Function.uncurry Q) (Icc 0 (3*s) ×ˢ Icc s (2*s)))
    (hp : ∀ θ ∈ Icc s (2*s), ContinuousOn (fun t => J t θ) (Icc 0 (3*s)) ∧
      ∀ t ∈ Ioo 0 (3*s), ∃ z, HasDerivAt (fun r => J r θ) z t ∧ -Q t θ / 3 - D ≤ z)
    (hu : ∀ t ∈ Icc 0 (3*s), ContinuousOn (J t) (Icc s (2*s)) ∧
      ∀ θ ∈ Ioo s (2*s), ∃ z, HasDerivAt (J t) z θ ∧ Q t θ - C ≤ z) :
    J 0 s ≤ J (3*s) (2*s) + (3*D+C)*s := by
  apply le_of_forall_pos_le_add
  intro ε hε
  have hc := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hq
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff_le.mp hc (ε/s) (by positivity)
  let A (t : ℝ) := s + t/3
  have localStep (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 3*s) (hd' : b-a ≤ δ) :
      J a (A a) ≤ J b (A b) + (D + C/3 + (ε/s)/3) * (b-a) := by
    have ha' : A a ∈ Icc s (2*s) := by unfold A; constructor <;> linarith
    have hb' : A b ≤ 2*s := by unfold A; linarith
    have hab' : A a < A b := by unfold A; linarith
    have h₁ := hp (A a) ha'
    have h₂ := hu b ⟨ha.trans hab.le,hb⟩
    obtain ⟨t,ht,ht'⟩ := slope (q := fun x => -Q x (A a)/3-D) h₁.1 h₁.2 ha hab hb
    obtain ⟨θ,hθ,hθ'⟩ := slope (q := fun x => Q b x - C) h₂.1 h₂.2 ha'.1 hab' hb'
    have hdist : dist (t,A a) (b,θ) ≤ δ := by
      rw [Prod.dist_eq]
      change max (dist t b) (dist (A a) θ) ≤ δ
      rw [Real.dist_eq,Real.dist_eq]
      unfold A at *
      exact max_le (abs_le.mpr (by constructor <;> linarith [ht.1,ht.2]))
        (abs_le.mpr (by constructor <;> linarith [hθ.1,hθ.2]))
    have he := hd (t,A a) ⟨⟨ha.trans ht.1.le,ht.2.le.trans hb⟩,ha'⟩ (b,θ)
      ⟨⟨ha.trans hab.le,hb⟩,ha'.1.trans hθ.1.le,hθ.2.le.trans hb'⟩ hdist
    change dist (Q t (A a)) (Q b θ) ≤ ε/s at he
    rw [Real.dist_eq] at he
    have h₃ := mul_le_mul_of_nonneg_right (abs_le.mp he).2 (sub_nonneg.mpr hab.le)
    unfold A at *
    linarith only [h₃,ht',hθ']
  have hh := partition (f := fun t => J t (A t)) hδ (by positivity : 0 ≤ 3*s) localStep
  dsimp only at hh
  rw [show A 0 = s by unfold A; ring,show A (3*s) = 2*s by unfold A; ring,
    show (D+C/3+(ε/s)/3)*(3*s) = (3*D+C)*s + ε by field_simp] at hh
  rwa [add_assoc]

end FengWangKac.ShortMiddle
