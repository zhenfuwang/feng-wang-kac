import FengWangKac.BoltzmannHSEaaShell

/-! # Dyadic angular windows share one center dissipation budget -/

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

def scale (s : ℝ) (i : ℕ) := s*(1/2:ℝ)^i

theorem scale_pos (hs : 0 < s) (i : ℕ) : 0 < scale s i := by
  unfold scale
  positivity

@[simp] theorem scale_zero (s : ℝ) : scale s 0 = s := by simp [scale]

theorem scale_succ (s : ℝ) (i : ℕ) : 2*scale s (i+1) = scale s i := by
  unfold scale
  rw [pow_succ]
  ring

theorem scale_antitone (hs : 0 < s) : Antitone (scale s) :=
  antitone_nat_of_succ_le fun i => by
    linarith only [scale_pos hs (i+1),scale_succ s i]

theorem scale_mul (H s : ℝ) (i : ℕ) : scale (H*s) i = H*scale s i := by
  unfold scale
  rw [mul_assoc]

theorem part_sum (hs : 0 < s) (ht : 0 ≤ θ) (n : ℕ) :
    ∑ i ∈ Finset.range n, part (scale s (i+1)) θ ≤ 1 := by
  have h : ∑ i ∈ Finset.range n, part (scale s (i+1)) θ =
      θ/(θ+scale s n)-θ/(θ+s) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,ih,part,scale_succ]
      ring
  have := scale_pos hs n
  rw [h]
  exact (sub_le_self _ (by positivity)).trans ((div_le_one (by positivity)).mpr (by linarith))

theorem rates (hb : b.Folded) (hs : 0 < s) (n : ℕ) (γ : ℝ) (e : Event) :
    (∑ i ∈ Finset.range n, full (windowLaw hb (scale_pos hs (i+1))) γ e) ≤ full b γ e := by
  have he (i : ℕ) : full (windowLaw hb (scale_pos hs (i+1))) γ e =
      part (scale s (i+1)) (arccos (cosine e.1 e.2))*full b γ e := by
    by_cases hz : speed e.1 = 0
    · simp [full,isotropic,hz]
    rw [full_eq hz,full_eq hz]
    change speed e.1 ^ γ * (part _ _ * b _) = _
    ring
  simp_rw [he,← Finset.sum_mul]
  exact mul_le_of_le_one_left ((full b γ).nonneg _) (part_sum hs (arccos_nonneg _) n)

theorem bill_rate (hf : LogSlice f c C a A L) (hb : b.Folded) (hγ : VerySoft γ) :
    Integrable (fun e => full b γ e * Center.cost f e) events ∧
    (∫ e, full b γ e * Center.cost f e ∂events) = Center.diss b γ f := by
  have hi := Center.cost_integrable hf hb hγ
  have hm := (full b γ).measurable.ennreal_ofReal
  have he : ∀ᵐ e ∂events, ENNReal.ofReal (full b γ e) < ⊤ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  rw [Rate.law,integrable_withDensity_iff_integrable_smul' hm he] at hi
  rw [Center.diss,Rate.law,integral_withDensity_eq_integral_toReal_smul hm he]
  simp only [ENNReal.toReal_ofReal ((full b γ).nonneg _),smul_eq_mul] at hi ⊢
  exact ⟨hi,trivial⟩

theorem angular_sum (hf : LogSlice f c C a A L) (hb : b.Folded) (hγ : VerySoft γ)
    (hs : 0 < s) (n : ℕ) :
    (∑ i ∈ Finset.range n, Center.diss (windowLaw hb (scale_pos hs (i+1))) γ f) ≤
      Center.diss b γ f := by
  have hi (i : ℕ) := bill_rate hf (windowLaw_folded hb (scale_pos hs (i+1))) hγ
  obtain ⟨hi₀,he₀⟩ := bill_rate hf hb hγ
  simp_rw [← he₀,← fun i => (hi i).2]
  rw [← integral_finset_sum _ fun i _ => (hi i).1]
  refine integral_mono (integrable_finset_sum _ fun i _ => (hi i).1) hi₀ fun e => ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (rates hb hs n γ e) (Center.cost_nonneg hf.density _)

end Nested.Endpoint
end Fisher.LocalCap
end FengWangKac.Boltzmann
