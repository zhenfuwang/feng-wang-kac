import FengWangKac.SharpDualScalarIBP

/-! # Integration by parts for the four affine modes -/

noncomputable section
open MeasureTheory Real Finset
open scoped InnerProductSpace
namespace FengWangKac.Sharp.DualFlux.Split

variable {N n m : ℕ} {e : Split N n m} {G H : ℝ} {f : Velocity → ℝ}
  {P : Configuration N → ℝ} {A S : Configuration N → Configuration N}
  {q : Configuration n → AffineMode}

theorem score_coordinates (b : OrthonormalBasis (Fin 4) ℝ AffineMode) (V : Configuration N) :
    scorePair e S 0 q V * P V =
      ∑ i, scalarTest e P S (b i) (fun X => ⟪b i,q X⟫_ℝ) 0 V := by
  simp only [scalarTest,scorePair_eq,← mul_div_assoc,← sum_mul,← sum_div,mul_sum]
  rw [sum_comm]
  apply congrArg (· * P V)
  apply congrArg (· / (m:ℝ))
  refine sum_congr rfl ?_
  intro j _
  generalize q (passive e V) = z
  conv_lhs => rw [← b.sum_repr' z]
  simp only [direction,map_sum,map_smul,smul_sum,inner_sum,real_inner_smul_right]
  refine sum_congr rfl fun i _ => ?_
  ring

theorem TestData.vector_ibp (h : TestData e P (shiftScore f A) q)
    (hx : FluxBounds f G H) (ha : HasWeakScore P A)
    (hi : Integrable (fun V => divMajor e f q V * P V)) :
    Integrable (fun V => scorePair e (shiftScore f A) 0 q V * P V) ∧
    |∫ V, scorePair e (shiftScore f A) 0 q V * P V| ≤ 4 * ∫ V, divMajor e f q V * P V := by
  have hdim : Module.finrank ℝ AffineMode = 4 := by
    rw [(WithLp.linearEquiv 2 ℝ (Velocity × ℝ)).finrank_eq,Module.finrank_prod]
    simp [Velocity]
  let b : OrthonormalBasis (Fin 4) ℝ AffineMode := hdim ▸ stdOrthonormalBasis ℝ AffineMode
  let w (i) (X) := ⟪b i,q X⟫_ℝ
  have hm (i) : Measurable (w i) := by
    have hc : Continuous (fun y : AffineMode => ⟪b i,y⟫_ℝ) := continuous_const.inner continuous_id
    exact hc.measurable.comp h.meas
  have hw (i) (X) : |w i X| ≤ ‖q X‖ := by
    simpa only [w,b.norm_eq_one,one_mul] using abs_real_inner_le_norm (b i) (q X)
  have it (i) := h.scalar_int (le_refl (0:ℝ)) (hm i) (hw i) (b.norm_eq_one i)
  simp_rw [score_coordinates b]
  refine ⟨integrable_finset_sum _ fun i _ => it i,?_⟩
  rw [integral_finset_sum _ fun i _ => it i]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have ht (i) := h.scalar_ibp hx ha hi (hm i) (hw i) (b.norm_eq_one i)
  simpa only [w,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] using
    sum_le_sum (s := univ) (fun i _ => ht i)

end FengWangKac.Sharp.DualFlux.Split
