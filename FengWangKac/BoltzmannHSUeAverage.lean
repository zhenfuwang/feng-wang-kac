import FengWangKac.BoltzmannHSUeRotate

/-! # A transverse-ball lower bound for every nonnegative recoil test -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Appendix.ClassicalUpgrade.HigherOrder
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {v w x y z ξ η ξ' η' : Velocity} {f g : Velocity → ℝ}
variable {u : ℝ → Velocity → ℝ} {H J : ℝ → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ} {b : Angular} {X : Spin}
variable {p q p' q' : ℝ}

variable {h α μ σ : ℝ}

open Decay
open Third
variable {n k j i : ℕ} {d : ℕ} {X₀ : Frame} {u₀ : Velocity}
variable {xs ys zs : List Velocity}

theorem grid_test (hf : TwoGaussians f c C a A) (hn : ∀ w, 0 ≤ f w)
    (hg : ∀ w, 0 ≤ g w) (hγ : VerySoft γ) (hz : point v z)
    (hs : 0 < X.1) :
    compactFloor c A * (Spread.weight γ X * (tent (spinTangent X-z)*g (spinTangent X))) ≤
      (2*radius v)^3 * ∑ n ∈ grid v, shifted f g v (sampleAngle v n) X := by
  have hR := radius_pos v
  have hw (n : ℕ) (_ : n ∈ grid v) : 0 ≤ shifted f g v (sampleAngle v n) X :=
    mul_nonneg (hg _) (hn _)
  by_cases hu : ‖spinTangent X-z‖ ≤ 1
  · obtain ⟨n,hN,hi⟩ := good_floor hf hz hs hu
    have hp := Finset.single_le_sum hw hN
    have hv := compactFloor_pos hf.lower_pos A
    have hl := mul_le_mul_of_nonneg_left (weight_bound hγ hz hs hu)
      (show 0 ≤ compactFloor c A * (tent (spinTangent X-z)*g (spinTangent X))
        from mul_nonneg hv.le (mul_nonneg (tent_nonneg _) (hg _)))
    refine le_trans (le_trans (le_of_eq (by ring)) hl) ?_
    rw [mul_comm _ ((2*radius v)^3)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left hi (hg _)).trans hp)
    exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left
      (hg _) (tent_le (spinTangent X-z))) hv.le).trans_eq (mul_comm _ _)
  rw [tent_zero (le_of_not_ge hu),zero_mul,mul_zero,mul_zero]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg hw)

def sweep := 8*(2*π+1)

theorem sweep_pos : 0 < sweep := by unfold sweep; positivity

theorem recoil_floor (hf : TwoGaussians f c C a A) (hn : ∀ w, 0 ≤ f w)
    (hg : ∀ w, 0 ≤ g w) (hc : Continuous g) (hγ : VerySoft γ) (hz : point v z)
    (hi : Integrable (test f g v) (spinLaw γ)) :
    compactFloor c A * (∫ w, tent (w-z)*g w) ≤
      sweep*radius v^4 * ∫ X, test f g v X ∂spinLaw γ := by
  obtain ⟨hi',he⟩ := Spread.compensate γ (π/2) (f := fun w => tent (w-z)*g w)
    (by fun_prop) (tent_product hc z)
  have hj n (_ : n ∈ grid v) := (preserve_test hi (sampleAngle v n)).1
  have ht := integral_mono_ae (hi'.const_mul (compactFloor c A))
    ((integrable_finset_sum _ hj).const_mul ((2*radius v)^3))
    ((spinLaw_pos γ).mono fun _ hs => grid_test hf hn hg hγ hz hs)
  rw [integral_const_mul,he,integral_const_mul,integral_finset_sum _ hj] at ht
  simp only [fun n => (preserve_test hi (sampleAngle v n)).2,Finset.sum_const,nsmul_eq_mul] at ht
  have hR := radius_pos v
  have hp : 0 ≤ ∫ X, test f g v X ∂spinLaw γ :=
    integral_nonneg fun _ => mul_nonneg (hg _) (hn _)
  refine ht.trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (grid_bound v)
    (by positivity : 0 ≤ (2*radius v)^3)).trans_eq (by unfold sweep; ring)) hp

end Appendix.ClassicalUpgrade.HigherOrder
end FengWangKac.Boltzmann
