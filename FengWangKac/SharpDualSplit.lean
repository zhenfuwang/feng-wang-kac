import FengWangKac.SharpDualAdmissible
import FengWangKac.SharpDualSum

/-!
# Selecting the larger endpoint weight

A two-sided estimate can be reduced to two one-sided estimates by
partitioning the pair space. This avoids division by either weight.
-/

noncomputable section
open MeasureTheory Real Finset
namespace FengWangKac.Sharp.DualFlux
open Ghost Rosenthal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {N r : ℕ} {l H a P B : ℝ} {f W : Velocity → ℝ} {R : Configuration N → ℝ}
  {U : Velocity × Velocity → E} {D : Velocity → Velocity → ℝ}

theorem budget_four {μ : Measure Velocity} (h : Budget (law μ N) R (fun i V => W (V i)) P) :
    Budget (law μ N) R (fun i V => 4 * W (V i)) (4*P) := by
  refine ⟨h.meas,h.pos,h.int,h.mass,fun i => (h.plain_int i).const_mul _,?_,?_,?_⟩
  · intro i
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (h.plain i) (by norm_num)
  · intro i
    simp_rw [mul_left_comm (R _) 4]
    exact (h.change_int i).const_mul _
  · intro i
    simp_rw [mul_left_comm (R _) 4,integral_const_mul]
    exact mul_le_mul_of_nonneg_left (h.change i) (by norm_num)

theorem split_estimate (hl : 0 < l) (hH : 0 < H) (hf : GaussianProfile l H f)
    (ha : 0 ≤ a) (hr : 0 < r) (har : a + (r:ℝ)⁻¹ ≤ 1)
    (hN : 8*(3*(r:ℝ)+4) ≤ ↑(N/3)) (hu : Measurable U)
    (hm : Measurable W) (hw : ∀ x, 0 ≤ W x)
    (hi : Integrable W (hf.toPositiveDensity.law : Measure Velocity))
    (hb : 0 ≤ B) (hn : ∀ x y, 0 ≤ D x y)
    (h : Budget (law (hf.toPositiveDensity.law : Measure Velocity) N)
      R (fun i V => W (V i)) P)
    (hd : TwoSided (hf.toPositiveDensity.law : Measure Velocity) (N/3) r D B)
    (he : ∀ x y, ‖U (x,y)‖^2 ≤ 4 * max (W x) (W y) * D y x) :
    Estimate (hf.toPositiveDensity.law : Measure Velocity) R a U
      (16 * Ghost.pairCost l H r * B * P) := by
  let μ := (hf.toPositiveDensity.law : Measure Velocity)
  haveI : IsProbabilityMeasure μ := inferInstanceAs
    (IsProbabilityMeasure (hf.toPositiveDensity.law : Measure Velocity))
  let F := fun z : Velocity × Velocity => if W z.2 ≤ W z.1 then U z else 0
  let G := fun z : Velocity × Velocity => if W z.2 ≤ W z.1 then 0 else U z
  have hs := measurableSet_le (hm.comp (measurable_snd (α := Velocity)))
    (hm.comp measurable_fst)
  have hF : Measurable F := Measurable.ite hs hu measurable_const
  have hG : Measurable G := Measurable.ite hs measurable_const hu
  have h₁ (x y : Velocity) : ‖F (x,y)‖^2 ≤ 4 * W x * D y x := by
    by_cases hxy : W y ≤ W x
    · simpa only [F,if_pos hxy,max_eq_left hxy] using he x y
    simp only [F,if_neg hxy,norm_zero,zero_pow (by decide : 2 ≠ (0:ℕ))]
    exact mul_nonneg (mul_nonneg (by norm_num) (hw _)) (hn _ _)
  have h₂ (x y : Velocity) : ‖G (x,y)‖^2 ≤ 4 * W y * D y x := by
    by_cases hxy : W y ≤ W x
    · simp only [G,if_pos hxy,norm_zero,zero_pow (by decide : 2 ≠ (0:ℕ))]
      exact mul_nonneg (mul_nonneg (by norm_num) (hw _)) (hn _ _)
    simpa only [G,if_neg hxy,max_eq_right (le_of_not_ge hxy)] using he x y
  let C := Ghost.pairCost l H r * B * (4*P)
  have hp (x) : 0 ≤ 4 * W x := mul_nonneg (by norm_num) (hw x)
  have hx : Estimate μ R a F C := by
    have hw' := hd.averaged (hi.const_mul 4) hF h₁
    obtain ⟨i,b⟩ := pair_test hl hH hf ha hr har hN hF hp hb (budget_four h) hw'
    exact ⟨hF.stronglyMeasurable,hd.integrable (hi.const_mul 4) hF h₁,i,b⟩
  have hy : Estimate μ R a G C := by
    obtain ⟨i,b⟩ := pair_test hl hH hf ha hr har hN hG hp hb (budget_four h)
      (hd.fixed (U := G) (W := fun y => 4 * W y) h₂)
    refine ⟨hG.stronglyMeasurable,?_,i,b⟩
    intro y
    have hm' : Measurable (fun x : Velocity => G (x,y)) := hG.comp
      (measurable_id.prodMk measurable_const)
    have hb' := (hd.envelope y).bounded
    obtain ⟨c,hc⟩ := hb'.bound
    have hi' : Integrable (fun x => D y x * (4 * W y)) μ :=
      (integrable_const _).bdd_mul hb'.meas.aestronglyMeasurable
        ⟨c,fun x => (Real.norm_eq_abs _).trans_le (hc x)⟩
    refine ((integrable_const (1:ℝ)).add'' hi').mono' hm'.aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    nlinarith [h₂ x y,sq_nonneg (‖G (x,y)‖ - 1)]
  have hsum := hx.add hy h.meas h.pos
  have hu' : F + G = U := by
    funext z
    simp only [Pi.add_apply,F,G]
    split <;> simp
  rw [hu',show 2 * (C + C) = 16 * Ghost.pairCost l H r * B * P by unfold C; ring] at hsum
  exact hsum

end FengWangKac.Sharp.DualFlux
