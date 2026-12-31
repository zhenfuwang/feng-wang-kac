import FengWangKac.BoltzmannHSEaaBall

/-! # Sum the normalized local prices without a logarithmic loss -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Fisher.LocalCap
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport

variable {v₀ v w x y z X Y Z U D' : Velocity} {e d : Direction} {f g : Velocity → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ η γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ}
variable {q p : Pair} {b : Angular} {W : Pair → ℝ} {S : Shell}


namespace Nested.Endpoint
variable {H J G P Q V W' I k ι : ℝ}

variable {n i j : ℕ} {θ α : ℝ}

theorem geometric (hα : 0 < α) :
    ∃ P > (0:ℝ), ∀ s ∈ Ioc (0:ℝ) 1, ∀ n, (∑ i ∈ Finset.range n, (scale s i)^α) ≤ P := by
  have ht : (1/2:ℝ)^α < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) hα
  have hh := sub_pos.mpr ht
  refine ⟨(1-(1/2:ℝ)^α)⁻¹,by positivity,?_⟩
  intro s hs n
  have he (i : ℕ) : scale s (i+1) = (1/2)*scale s i := by
    linarith only [scale_succ s i]
  have hz : (1-(1/2:ℝ)^α)*(∑ i ∈ Finset.range n, (scale s i)^α) =
      s^α-(scale s n)^α := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,mul_add,ih,he,Real.mul_rpow (by norm_num) (scale_pos hs.1 _).le]
      ring
  rw [← mul_le_mul_iff_right₀ hh,hz,mul_inv_cancel₀ hh.ne']
  exact (sub_le_self _ (Real.rpow_nonneg (scale_pos hs.1 _).le _)).trans
    (Real.rpow_le_one hs.1.le hs.2 hα.le)

theorem window_sum (hf : LogSlice f c C a A L) (hb : b.Folded) (hγ : VerySoft γ)
    (hs : 0 < s) (hH : 0 < H) (n : ℕ) :
    (∑ i ∈ Finset.range n, Center.diss (windowLaw hb (mul_pos hH (scale_pos hs i))) γ f) ≤
      Center.diss b γ f := by
  refine le_trans (le_of_eq ?_) (angular_sum hf hb hγ (show 0 < 2*(H*s) by positivity) n)
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : scale (2*(H*s)) (i+1) = H*scale s i := by
    rw [scale_mul,scale_succ,scale_mul]
  congr 2
  exact he.symm

theorem power_sum_mul (g : Velocity → ℝ) (x : Velocity) (α G H s : ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, powerAt g x α (G*(H*scale s i))) = powerSum g x α (G*(H*s)) n := by
  simp only [powerAt,powerSum,scale_mul]

theorem prices (hf : LogSlice f c C a A L) (hb : b.Folded) (hγ : VerySoft γ)
    (hs : 0 < s) (hH : 1 ≤ H) (hQ : 0 < Q) (n : ℕ)
    (hp : (∑ i ∈ Finset.range n, (scale s i)^(1-ν₀)) ≤ P)
    (hg : powerSum f x (2+ν₀) s n ≤ J)
    (hg' : powerSum f x (2+ν₀) (G*(H*s)) n ≤ J)
    (h : ∀ i, powerAt (FisherAt f) x ν₀ (scale s i) ≤ Q *
        (H*((scale s i)^(1-ν₀)+Center.diss (windowLaw hb
          (mul_pos (zero_lt_one.trans_le hH) (scale_pos hs i))) γ f)+
          (powerAt f x (2+ν₀) (scale s i) + powerAt f x (2+ν₀) (G*(H*scale s i)))/H)) :
    powerSum (FisherAt f) x ν₀ s n ≤ Q*(H*(P+Center.diss b γ f)+(J+J)/H) := by
  have ht := zero_lt_one.trans_le hH
  have hu := window_sum hf hb hγ hs ht n
  refine (Finset.sum_le_sum fun i (_ : i ∈ Finset.range n) => h i).trans ?_
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_add_distrib,
    ← Finset.sum_div,Finset.sum_add_distrib,power_sum_mul]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left (add_le_add hp hu) ht.le)
      (div_le_div_of_nonneg_right (add_le_add hg hg') ht.le)) hQ.le

end Nested.Endpoint
end Fisher.LocalCap
end FengWangKac.Boltzmann
