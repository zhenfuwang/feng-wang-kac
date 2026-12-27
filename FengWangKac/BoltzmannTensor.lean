import FengWangKac.BoltzmannMaster

/-! # Tensorization of a single particle-pair generator -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann

variable {n : ℕ} {i j : Fin n} {V : Configuration n} {p : Pair} {z u : Velocity}
  {σ τ : Direction} {r s : ℝ}
variable {W : Rate} {F : Configuration n → ℝ} {f : Velocity → ℝ}

variable {g φ : Velocity → ℝ} {L C : ℝ}

def remaining (f : Velocity → ℝ) (Y : Others i j) := ∏ k, f (Y k)

theorem integral_remaining (i j : Fin n) (hm : (∫ v, f v) = 1) :
    (∫ Y : Others i j, remaining f Y) = 1 := by
  unfold remaining
  rw [integral_fintype_prod_volume_eq_pow,hm,one_pow]

theorem split_product (h : i ≠ j) (V : Configuration n) (f : Velocity → ℝ) :
    tensorDensity f V = product f f (extract i j V) * remaining f (separate h V).2 := by
  have he := Fintype.prod_subtype_mul_prod_subtype (fun k => k = i ∨ k = j)
    (fun k => f (V k))
  rw [tensorDensity,← he,← Equiv.prod_comp (indices h)
    (fun k : Chosen i j => f (V k.val)),Fin.prod_univ_two]
  rfl

theorem separate_collide (h : i ≠ j) (V : Configuration n) (σ : Direction) :
    (separate h (collide i j V σ)).2 = (separate h V).2 := by
  rw [collide,if_neg h,separate_replace]

theorem step_product (W : Rate) (h : i ≠ j) (V : Configuration n) (f : Velocity → ℝ) :
    step W i j (tensorDensity f) V = W.pair.generator (product f f) (extract i j V) *
      remaining f (separate h V).2 := by
  unfold step
  simp_rw [split_product h,extract_collide h,separate_collide h,← sub_mul,← mul_assoc,
    integral_mul_const]
  simp only [Jump.generator,Jump.move,Rate.pair_target,after]
  rfl

theorem integrate_pair (h : i ≠ j) (hm : (∫ v, f v) = 1) (H : Pair → ℝ) :
    (∫ V, H (extract i j V) * remaining f (separate h V).2) = ∫ p, H p := by
  have he := (separate_preserving h).integral_comp'
    (fun z => H z.1 * remaining f z.2)
  rw [Measure.volume_eq_prod,integral_prod_mul H (remaining (i := i) (j := j) f),integral_remaining i j hm,mul_one] at he
  exact he

theorem product_pair_integral (h : i ≠ j) (hm : (∫ v, f v) = 1) (H : Pair → ℝ) :
    (∫ V, H (extract i j V) * tensorDensity f V) = ∫ p, H p * product f f p := by
  simp_rw [split_product h,← mul_assoc]
  exact integrate_pair h hm (fun p => H p * product f f p)

theorem step_pair_integral (W : Rate) (h : i ≠ j) (hm : (∫ v, f v) = 1) (H : Pair → ℝ) :
    (∫ V, H (extract i j V) * step W i j (tensorDensity f) V) =
      ∫ p, H p * W.pair.generator (product f f) p := by
  simp_rw [step_product W h,← mul_assoc]
  exact integrate_pair h hm (fun p => H p * W.pair.generator (product f f) p)

end FengWangKac.Boltzmann
