import FengWangKac.SharpFirstDomination
import FengWangKac.SharpFirstMarginal
import FengWangKac.SharpFirstSingular

/-! # Integrability of the particle majorant at fixed particle count -/

noncomputable section
open MeasureTheory Finset
namespace FengWangKac.Sharp.First

variable {n : ℕ} {P : Configuration n → ℝ} {g W : Velocity → ℝ} {K D : ℝ}

def majorConstant (n : ℕ) (K D : ℝ) :=
  (∑ i : Fin n, ∑ _j ∈ Ioi i, (K + 8 * (D+D))) / n

theorem pair_moment (hi : ∀ i : Fin n, Integrable (fun V => W (V i) * P V))
    (hb : ∀ i : Fin n, (∫ V, W (V i) * P V) ≤ D)
    (hk : ∀ i j : Fin n, i ≠ j → Integrable (fun V => ‖V i - V j‖⁻¹ ^ 2 * P V) ∧
      (∫ V, ‖V i - V j‖⁻¹ ^ 2 * P V) ≤ K) (i j : Fin n) (hne : i ≠ j) :
    Integrable (fun V => pairMajor W (V i) (V j) * P V) ∧
    (∫ V, pairMajor W (V i) (V j) * P V) ≤ K + 8*(D+D) := by
  obtain ⟨hs,ht⟩ := hk i j hne
  have hx := (hi i).add'' (hi j)
  simp only [pairMajor,add_mul,mul_assoc]
  refine ⟨hs.add (hx.const_mul _),?_⟩
  rw [integral_add hs (hx.const_mul _),integral_const_mul,integral_add (hi i) (hi j)]
  exact add_le_add ht (mul_le_mul_of_nonneg_left (add_le_add (hb i) (hb j)) (by norm_num))

theorem particle_moment (hn : 1≤n) (hi : Integrable P) (hp : 0 ≤ᵐ[volume] P)
    (he : ExchangeableDensity P) (hg : g =ᵐ[volume] oneVelocity hn P) (hm : Measurable W)
    (hx : Integrable (fun v => W v * g v)) (hb : (∫ v, W v * g v) ≤ D)
    (hk : ∀ i j : Fin n, i ≠ j → Integrable (fun V => ‖V i - V j‖⁻¹ ^ 2 * P V) ∧
      (∫ V, ‖V i - V j‖⁻¹ ^ 2 * P V) ≤ K) :
    Integrable (fun V => particleMajor W V * P V) ∧
    (∫ V, particleMajor W V * P V) ≤ majorConstant n K D := by
  have hu := label_moment hn hi hp he hg hm hx
  have h (i j : Fin n) (hj : j ∈ Ioi i) :=
    pair_moment (fun i => (hu i).1) (fun i => (hu i).2.trans_le hb) hk i j (mem_Ioi.mp hj).ne
  have hs (i : Fin n) := integrable_finset_sum (Ioi i) (fun j hj => (h i j hj).1)
  simp only [particleMajor,div_mul_eq_mul_div,sum_mul]
  refine ⟨(integrable_finset_sum univ (fun i _ => hs i)).div_const _,?_⟩
  rw [integral_div,integral_finset_sum _ (fun i _ => hs i)]
  simp_rw [fun i => integral_finset_sum _ (fun j hj => (h i j hj).1)]
  exact div_le_div_of_nonneg_right (sum_le_sum (fun i _ =>
    sum_le_sum (fun j hj => (h i j hj).2))) (Nat.cast_nonneg _)

end FengWangKac.Sharp.First
