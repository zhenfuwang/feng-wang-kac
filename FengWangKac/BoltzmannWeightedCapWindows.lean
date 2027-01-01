import FengWangKac.BoltzmannWeightedCapAngular
import FengWangKac.BoltzmannHSEaaSum

/-! # Summability of the polynomially weighted angular windows -/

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
namespace Polynomial
open PowerWeight.Retained
variable (j₀ : ℕ)

theorem bill_rate (hf : LogSlice f c C a A L) (hb : b.Folded) (hγ : VerySoft γ) :
    Integrable (fun e => full b γ e * PowerWeight.Retained.cost j₀ f e) events ∧
    (∫ e, full b γ e * PowerWeight.Retained.cost j₀ f e ∂events) = PowerWeight.Retained.diss j₀ b γ f := by
  have hi := PowerWeight.Retained.cost_integrable j₀ hf hb hγ
  have hm := (full b γ).measurable.ennreal_ofReal
  have he : ∀ᵐ e ∂events, ENNReal.ofReal (full b γ e) < ⊤ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  rw [Rate.law,integrable_withDensity_iff_integrable_smul' hm he] at hi
  rw [PowerWeight.Retained.diss,Rate.law,integral_withDensity_eq_integral_toReal_smul hm he]
  simp only [ENNReal.toReal_ofReal ((full b γ).nonneg _),smul_eq_mul] at hi ⊢
  exact ⟨hi,trivial⟩

theorem angular_sum (hf : LogSlice f c C a A L) (hb : b.Folded) (hγ : VerySoft γ)
    (hs : 0 < s) (n : ℕ) :
    (∑ i ∈ Finset.range n, PowerWeight.Retained.diss j₀ (windowLaw hb (scale_pos hs (i+1))) γ f) ≤
      PowerWeight.Retained.diss j₀ b γ f := by
  have hi (i : ℕ) := bill_rate j₀ hf (windowLaw_folded hb (scale_pos hs (i+1))) hγ
  obtain ⟨hi₀,he₀⟩ := bill_rate j₀ hf hb hγ
  simp_rw [← he₀,← fun i => (hi i).2]
  rw [← integral_finset_sum _ fun i _ => (hi i).1]
  refine integral_mono (integrable_finset_sum _ fun i _ => (hi i).1) hi₀ fun e => ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (rates hb hs n γ e) (PowerWeight.Retained.cost_nonneg j₀ hf.density _)

theorem window_sum (hf : LogSlice f c C a A L) (hb : b.Folded) (hγ : VerySoft γ)
    (hs : 0 < s) (hH : 0 < H) (n : ℕ) :
    (∑ i ∈ Finset.range n, PowerWeight.Retained.diss j₀ (windowLaw hb (mul_pos hH (scale_pos hs i))) γ f) ≤
      PowerWeight.Retained.diss j₀ b γ f := by
  refine le_trans (le_of_eq ?_) (angular_sum j₀ hf hb hγ (show 0 < 2*(H*s) by positivity) n)
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : scale (2*(H*s)) (i+1) = H*scale s i := by
    rw [scale_mul,scale_succ,scale_mul]
  congr 2
  exact he.symm

theorem prices (hf : LogSlice f c C a A L) (hb : b.Folded) (hγ : VerySoft γ)
    (hs : 0 < s) (hH : 1 ≤ H) (hQ : 0 < Q) (n : ℕ)
    (hp : (∑ i ∈ Finset.range n, (scale s i)^(1-ν₀)) ≤ P)
    (hg : powerSum f x (2+ν₀) s n ≤ J)
    (hg' : powerSum f x (2+ν₀) (G*(H*s)) n ≤ J)
    (h : ∀ i, powerAt (FisherAt f) x ν₀ (scale s i) ≤ Q *
        (H*((scale s i)^(1-ν₀)+discount j₀ x * PowerWeight.Retained.diss j₀ (windowLaw hb
          (mul_pos (zero_lt_one.trans_le hH) (scale_pos hs i))) γ f)+
          (powerAt f x (2+ν₀) (scale s i) + powerAt f x (2+ν₀) (G*(H*scale s i)))/H)) :
    powerSum (FisherAt f) x ν₀ s n ≤ Q*(H*(P+discount j₀ x * PowerWeight.Retained.diss j₀ b γ f)+(J+J)/H) := by
  have ht := zero_lt_one.trans_le hH
  have hu := mul_le_mul_of_nonneg_left (window_sum j₀ hf hb hγ hs ht n) (discount_pos j₀ x).le
  refine (Finset.sum_le_sum fun i (_ : i ∈ Finset.range n) => h i).trans ?_
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_add_distrib,
    ← Finset.sum_div,Finset.sum_add_distrib,power_sum_mul,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left (add_le_add hp hu) ht.le)
      (div_le_div_of_nonneg_right (add_le_add hg hg') ht.le)) hQ.le

end Polynomial
end Nested.Endpoint
end Fisher.LocalCap
end FengWangKac.Boltzmann
