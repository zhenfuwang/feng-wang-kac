import FengWangKac.KacProcessBalance

/-! # Induction on bounded measurable functions with uniform pointwise limits -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace FengWangKac.KacProcess

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
variable {s t c B C : ℝ} {u v u' v' H : Ω → ℝ} {d e : ℝ → Ω → ℝ}
variable {A : Set Ω}

/-- The predicate can refer to a larger sigma algebra on the same space. -/
theorem bounded_induction (P : (Ω → ℝ) → Prop)
    (piece : ∀ A : Set Ω, MeasurableSet A → ∀ c : ℝ, P (A.indicator fun _ => c))
    (add : ∀ f g, P f → P g → P (fun x => f x + g x))
    (limit : ∀ (f : ℕ → Ω → ℝ) B, (∀ n, P (f n)) → (∀ n x, |f n x| ≤ B) →
      (∀ x, Tendsto (fun n => f n x) atTop (𝓝 (H x))) → P H)
    (hm : Measurable H) (hb : ∀ x, |H x| ≤ B) : P H := by
  classical
  have simple (f : SimpleFunc Ω ℝ) : P f := by
    induction f using SimpleFunc.induction with
    | @const c A hA =>
      exact piece A hA c
    | @add f g _ hf hg => exact add _ _ hf hg
  let S := {a : ℝ | |a| ≤ max 0 B}
  have hz : 0 ∈ S := by simp [S]
  refine limit (fun n => SimpleFunc.approxOn H hm S 0 hz n) (max 0 B)
    (fun _ => simple _) (SimpleFunc.approxOn_mem hm hz) ?_
  intro x
  exact SimpleFunc.tendsto_approxOn hm hz (subset_closure ((hb x).trans (le_max_right _ _)))

end FengWangKac.KacProcess
