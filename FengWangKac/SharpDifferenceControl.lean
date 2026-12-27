import FengWangKac.SharpDifferenceLipschitz

/-! # Pointwise data for the short distance estimate -/

noncomputable section
open MeasureTheory Real Finset Metric
open scoped ContDiff InnerProductSpace
namespace FengWangKac.Sharp.Difference
open Higher HigherBernstein Bernstein Common

variable {l L G H c Q A B C h η : ℝ} {q m n : ℕ}
  {u s f g : Velocity → ℝ} {φ : Velocity → Velocity} {v w z : Velocity}

variable {X R E : ℝ}

structure Control (s : Velocity → ℝ) (φ : Velocity → Velocity) (q : ℕ) (h X C : ℝ) :
    Prop where
  density : ContDiff ℝ ∞ s
  pos : ∀ v, 0 < s v
  reg : ContDiff ℝ ∞ φ
  lip : ∀ v w, |root s q v - root s q w| ≤ C * X / h * ‖v-w‖
  val : ∀ v, ‖φ v‖ ≤ C * X / h / root s q v
  der : ∀ v i j, |partialD [j] (fun z => φ z i) v| ≤ C * X / h^2 / root s q v
  top : ∀ v (I : Word), I.length = q → ∀ i,
    |partialD I (fun z => φ z i) v| ≤ C * X / h^(q+1) / root s q v

theorem control (hl : 0 < l) (hL : 0 < L) (G H : ℝ) (hc : 0 < c)
    (hQ : 0 < Q) (hq : 0 < q) :
    ∃ C ≥ (1:ℝ), ∀ (x : Sample l L G H c Q) (X : ℝ), 1 ≤ X → x.now.h⁻¹ ≤ X^q →
      Control x.sum (First.phi x.g x.now.ref) q x.now.h X C := by
  obtain ⟨A,hA,ha⟩ := root_lipschitz hl hL G H hc hQ hq
  obtain ⟨B,hB,hb⟩ := score_pointwise hl hL G H hc hQ hq 0
  obtain ⟨D,hD,hd⟩ := score_pointwise hl hL G H hc hQ hq 1
  obtain ⟨E,hE,he⟩ := score_pointwise hl hL G H hc hQ hq q
  let C := A + 3*B + D + E
  refine ⟨C,by dsimp [C]; linarith,fun x X hX hx =>
    ⟨x.sum_smooth,x.positive,Balance.phi_cont x.smooth x.now.smooth x.nonneg x.now.positive,
      fun v w => ?_,fun v => ?_,fun v i j => ?_,fun v I hI i => ?_⟩⟩
  all_goals
    have hp := x.now.small
    have hr := root_pos x.sum q v
    have hX' := zero_lt_one.trans_le hX
  · exact (ha x X hX hx v w).trans (by gcongr; unfold C; linarith)
  · have ht : ∀ i, |First.phi x.g x.now.ref v i| ≤ B * X / x.now.h / root x.sum q v :=
      fun i => by simpa only [nil,zero_add,pow_one] using hb x X hX hx v [] rfl i
    refine (components ht).trans ?_
    rw [← mul_div_assoc,← mul_div_assoc,← mul_assoc]
    gcongr
    unfold C
    linarith
  · refine (hd x X hX hx v [j] rfl i).trans ?_
    gcongr
    unfold C
    linarith
  exact (he x X hX hx v I hI i).trans (by gcongr; unfold C; linarith)

end FengWangKac.Sharp.Difference
