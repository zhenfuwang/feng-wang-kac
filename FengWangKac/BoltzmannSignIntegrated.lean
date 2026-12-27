import FengWangKac.BoltzmannLinearSwap

/-! # A square exponential bound for signed sums in real L² -/

noncomputable section
open MeasureTheory Real Finset Filter
open scoped InnerProductSpace Topology ENNReal

namespace FengWangKac.Boltzmann.Sums
open Sharp.Rosenthal Sharp.Ghost

variable {n N : ℕ} {A B C D a b c d s t r p q : ℝ}
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
variable {G : Set (Fin n → α)} {H : α × α → ℝ} {g : α → ℝ}

omit [IsProbabilityMeasure μ] in
theorem l2_square {f : α → ℝ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ y, f y ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with y hy
  rw [hy,real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]

omit [IsProbabilityMeasure μ] in
theorem partial_ae {u : Fin n → α → ℝ} (hi : ∀ i, MemLp (u i) 2 μ)
    (I : Finset (Fin n)) (x : Mask n) :
    ⇑(partialSum (fun i => (hi i).toLp (u i)) I x) =ᵐ[μ]
      fun y => ∑ i ∈ I, sign i x * u i y := by
  induction I using Finset.induction_on with
  | empty => simp [partialSum]; exact Lp.coeFn_zero ℝ 2 μ
  | @insert i I h ih =>
    let v := fun j => (hi j).toLp (u j)
    have ht : term v i x = sign i x • v i := by
      by_cases h' : i ∈ x <;> simp [term,sign,h']
    have he : partialSum v (insert i I) x = term v i x + partialSum v I x := sum_insert h
    change ⇑(partialSum v (insert i I) x) =ᵐ[μ] _
    rw [he,ht]
    filter_upwards [Lp.coeFn_add (sign i x • v i) (partialSum v I x),
      Lp.coeFn_smul (sign i x) (v i),ih,(hi i).coeFn_toLp] with y ha hb hc hd
    simpa only [Pi.add_apply,hb,Pi.smul_apply,smul_eq_mul,v,hc,hd,sum_insert h] using ha

omit [IsProbabilityMeasure μ] in
theorem sign_integral_square {u : Fin n → α → ℝ} (hi : ∀ i, MemLp (u i) 2 μ)
    (ht : 0 ≤ t) (he : 4*t*(∑ i, ∫ y, u i y ^ 2 ∂μ) ≤ 1) :
    avg (fun x => exp (t * ∫ y, (∑ i, sign i x * u i y)^2 ∂μ)) ≤ exp (1/2) := by
  let v := fun i => (hi i).toLp (u i)
  have hh : 4*t*(∑ i, ‖v i‖ ^ 2) ≤ 1 := by simpa only [v,l2_square] using he
  have hu (x : Mask n) : ‖partialSum v univ x‖ ^ 2 =
      ∫ y, (∑ i, sign i x * u i y)^2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [partial_ae hi univ x] with y hy
    unfold v
    rw [hy,real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]
  simp_rw [← hu]
  exact (sign_square v univ ht hh).trans (exp_le_exp.mpr (by linarith only [hh]))

end FengWangKac.Boltzmann.Sums
