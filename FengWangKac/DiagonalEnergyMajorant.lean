import FengWangKac.DiagonalEnergyGradient
import FengWangKac.DiagonalEnergyMixed
import FengWangKac.Flux

/-!
# An integrable bound uniform in the diagonal cutoff scale

For a single radial factor the self contribution is zero. Every remaining
term is bounded by an inverse square times an inverse norm on distinct
edges. An elementary quadratic bound reduces this to the locally
integrable mixed inverse squares. The product rule preserves the
existence of an integrable bound for each pair cost.
-/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff InnerProductSpace

namespace FengWangKac.DiagonalEnergy

variable {N : ℕ} {i j k l : Fin N} {K : Set (Configuration N)}

private theorem coulomb_bound {z w p : Velocity} {C : ℝ}
    (hp : ‖p‖ ≤ C * ‖w‖⁻¹) :
    ⟪p,coulomb z p⟫_ℝ ≤
      C ^ 2 * ((‖w‖ ^ 2)⁻¹ + (‖w‖ ^ 2)⁻¹ * (‖z‖ ^ 2)⁻¹) := by
  have hz : ‖z‖⁻¹ ≤ 1 + (‖z‖ ^ 2)⁻¹ := by
    rw [← inv_pow]
    nlinarith [sq_nonneg (‖z‖⁻¹ - 1/2)]
  calc
    _ ≤ ‖p‖ * (‖p‖ / ‖z‖) := (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (norm_coulomb_le z p) (norm_nonneg _)))
    _ = ‖p‖ ^ 2 * ‖z‖⁻¹ := by rw [← mul_div_assoc,← sq,div_eq_mul_inv]
    _ ≤ (C * ‖w‖⁻¹) ^ 2 * (1 + (‖z‖ ^ 2)⁻¹) :=
      mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hp 2) hz (by positivity) (sq_nonneg _)
    _ = _ := by rw [mul_pow,inv_pow,mul_assoc,mul_add (‖w‖ ^ 2)⁻¹,mul_one]

private def Majorant (K : Set (Configuration N)) (f : ℕ → Configuration N → ℝ) (k l : Fin N) :=
  ∃ B : Configuration N → ℝ, Integrable B (volume.restrict K) ∧
    ∀ n V, pairCost V (fun a => particleGradient (f n) a V) k l ≤ B V

private theorem factor_majorant (hK : IsCompact K) (hij : i < j) (hkl : k < l) :
    Majorant K (factor i j) k l := by
  by_cases he : (i,j) = (k,l)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact ⟨fun _ => 0,integrable_zero _ _ _,fun n V => (factor_self_cost hij.ne n V).le⟩
  obtain ⟨C,hC,hgrad⟩ := factor_gradient_bound (N := N)
  have h₁ := integrableOn_inverse_square_separation hij.ne hK
  have h₂ := integrableOn_mixed_inverse_square hij hkl he hK
  unfold IntegrableOn at h₁ h₂
  refine ⟨_, (h₁.add'' h₂).const_mul ((2 * C) ^ 2),?_⟩
  intro n V
  apply coulomb_bound
  refine (norm_sub_le _ _).trans ?_
  rw [mul_assoc,two_mul]
  exact add_le_add (hgrad n i j hij.ne V k) (hgrad n i j hij.ne V l)

private theorem square_sum (x y : Velocity) {a b : ℝ}
    (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) :
    ‖a • x + b • y‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  have h : ‖a • x + b • y‖ ≤ ‖x‖ + ‖y‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_of_nonneg ha.1,Real.norm_of_nonneg hb.1]
    exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) ha.2)
      (mul_le_of_le_one_left (norm_nonneg _) hb.2)
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (by nlinarith [sq_nonneg (‖x‖ - ‖y‖)])

private theorem product_cost {f g : Configuration N → ℝ}
    (V : Configuration N) (hf : DifferentiableAt ℝ f V) (hg : DifferentiableAt ℝ g V)
    (ha : f V ∈ Icc 0 1) (hb : g V ∈ Icc 0 1) (k l : Fin N) :
    pairCost V (fun a => particleGradient (f * g) a V) k l ≤
      2 * (pairCost V (fun a => particleGradient g a V) k l +
        pairCost V (fun a => particleGradient f a V) k l) := by
  simp only [pairCost,coulomb_quadratic,particleGradient_mul hf hg]
  rw [add_sub_add_comm,← smul_sub,← smul_sub,map_add,map_smul,map_smul,
    ← add_div,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (square_sum _ _ ha hb) (by positivity)

private theorem block_majorant (hK : IsCompact K) (hkl : k < l)
    (S : Finset (Fin N × Fin N)) (hS : S ⊆ edges N) : Majorant K (block S) k l := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0,integrable_zero _ _ _,?_⟩
    intro n V
    simp [block,pairCost,particleGradient,gradient]
  | @insert p S hp ih =>
    obtain ⟨hp',hs⟩ := Finset.insert_subset_iff.mp hS
    obtain ⟨B,hB,hb⟩ := ih hs
    obtain ⟨C,hC,hc⟩ := factor_majorant hK (Finset.mem_filter.mp hp').2 hkl
    refine ⟨_,(hB.add'' hC).const_mul 2,?_⟩
    intro n V
    rw [show block (insert p S) n = factor p.1 p.2 n * block S n by
      rw [block,Finset.prod_insert hp,block]]
    refine (product_cost V ((factor_smooth _ _ n).differentiable (by simp) V)
      ((block_smooth _ n).differentiable (by simp) V) (factor_range _ _ n V)
      (block_range _ n V) k l).trans ?_
    exact mul_le_mul_of_nonneg_left (add_le_add (hb n V) (hc n V)) zero_le_two

/-- A single integrable function on K controls the collision energy at
every scale. No lower bound on the particle count is needed. -/
theorem majorant (hK : IsCompact K) :
    ∃ B : Configuration N → ℝ, IntegrableOn B K ∧
      ∀ n V, collisionForm V (fun i => particleGradient (diagonalCutoff n) i V) ≤ B V := by
  have hb (k l : Fin N) (hkl : k < l) := block_majorant hK hkl (edges N) (Finset.Subset.refl _)
  unfold Majorant at hb
  choose! B hi hcost using hb
  refine ⟨fun V => (∑ k, ∑ l with k < l, B k l V) / N,?_,?_⟩
  · exact (integrable_finset_sum _ fun k _ => integrable_finset_sum _ fun l hl =>
      hi k l (Finset.mem_filter.mp hl).2).div_const (N : ℝ)
  · intro n V
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    exact Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l hl =>
      hcost k l (Finset.mem_filter.mp hl).2 n V

end FengWangKac.DiagonalEnergy
