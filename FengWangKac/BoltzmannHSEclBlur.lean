import FengWangKac.BoltzmannHSEclBeam

/-! # A reciprocal cubic factor for the displacement averaged over the reserved ball -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LocalMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}

variable {p q : Pair} {δ₀ R₀ C₀ C₁ κ : ℝ}
open Fisher.LocalCap
namespace Frozen

variable {F₀ : Velocity → ℝ} {U : Frame}
def aim (r : ℝ) (f : Velocity → ℝ) (x z : Velocity) :=
  ∫ v in closedBall (x-z) (2*r), f v

theorem aim_meas (hf : Density f) (r : ℝ) (x : Velocity) :
    Measurable (aim r f x) := by
  have hm : Measurable (fun p : Velocity × Velocity =>
      (closedBall (x-p.1) (2*r)).indicator f p.2) := by
    simp only [indicator,mem_closedBall]
    exact Measurable.ite (measurableSet_le
      (measurable_snd.dist (measurable_const.sub measurable_fst)) measurable_const)
      (hf.measurable.comp measurable_snd) measurable_const
  unfold aim
  simp_rw [← integral_indicator measurableSet_closedBall]
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem aim_mem (hf : Density f) (r : ℝ) (x z : Velocity) :
    aim r f x z ∈ Icc 0 1 :=
  ⟨integral_nonneg hf.nonneg,
    (setIntegral_le_integral hf.integrable (ae_of_all _ hf.nonneg)).trans_eq hf.mass⟩

theorem displacement_geometry (hr : 0 < r) (hX : 1 ≤ X)
    (hK : 1 ≤ K) (ht : t ∈ Icc (K*r/4) (K*r)) (hz : ‖z‖ ≤ 8*X)
    (hv : v ∈ closedBall (x-t • z) (2*r)) :
    z ∈ closedBall (t⁻¹ • (x-v)) (8/K) ∧ v ∈ closedBall x (32*X*K*r) := by
  have hk := zero_lt_one.trans_le hK
  have h₀ : 0 < t := (by positivity : 0 < K*r/4).trans_le ht.1
  rw [mem_closedBall,dist_eq_norm] at hv
  constructor
  · rw [mem_closedBall,dist_eq_norm,show z-t⁻¹ • (x-v) = t⁻¹ • (v-(x-t • z)) by
      rw [show v-(x-t • z) = t • z-(x-v) by abel,smul_sub _ (t • z),inv_smul_smul₀ h₀.ne'],
      norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr h₀.le)]
    exact (mul_le_mul_of_nonneg_left hv (inv_nonneg.mpr h₀.le)).trans
      (by rw [inv_mul_eq_div,div_le_div_iff₀ h₀ hk]; linarith [ht.1])
  rw [mem_closedBall,dist_eq_norm]
  have hh := norm_sub_le_norm_sub_add_norm_sub v (x-t • z) x
  rw [sub_right_comm x,sub_self,zero_sub,norm_neg,norm_smul,Real.norm_of_nonneg h₀.le] at hh
  have hu := mul_le_mul ht.2 hz (norm_nonneg _) (by positivity)
  have h₁ : 1 ≤ X*K := one_le_mul_of_one_le_of_one_le hX hK
  linarith only [hh,hv,hu,le_mul_of_one_le_left hr.le h₁,hr]

def blurCharge := π*4/3*(8:ℝ)^3

theorem blur_pos : 0 < blurCharge := by unfold blurCharge; positivity

theorem travel (hf : Density f) (hr : 0 < r) (hX : 1 ≤ X) (hK : 1 ≤ K)
    (ht : t ∈ Icc (K*r/4) (K*r)) (x v : Velocity) :
    (∫ z : Velocity, cutoff X ‖z‖ * (closedBall (x-t • z) (2*r)).indicator f v) ≤
      (blurCharge/K^3)*(closedBall x (32*X*K*r)).indicator f v := by
  let E := closedBall (t⁻¹ • (x-v)) (8/K)
  let W := (closedBall x (32*X*K*r)).indicator f v
  have hw : 0 ≤ W := indicator_nonneg (fun _ _ => hf.nonneg _) _
  have hi : IntegrableOn (fun _ => W) E := integrableOn_const measure_closedBall_lt_top.ne
  refine (integral_mono_of_nonneg (ae_of_all _ fun z => mul_nonneg (cutoff_nn _ _)
    (indicator_nonneg (fun _ _ => hf.nonneg _) _))
    (hi.integrable_indicator measurableSet_closedBall) (ae_of_all _ fun z => ?_)).trans_eq ?_
  · dsimp only
    have hh : 0 ≤ E.indicator (fun _ => W) z := indicator_nonneg (fun _ _ => hw) _
    by_cases hz : ‖z‖ ≤ 8*X
    · rw [cutoff,if_pos hz,one_mul]
      by_cases hv : v ∈ closedBall (x-t • z) (2*r)
      · obtain ⟨h₁,h₂⟩ := displacement_geometry hr hX hK ht hz hv
        rw [indicator_of_mem hv,indicator_of_mem (show z ∈ E from h₁),show W = f v from
          indicator_of_mem h₂ _]
      rw [indicator_of_notMem hv]
      exact hh
    rw [cutoff,if_neg hz,zero_mul]
    exact hh
  rw [integral_indicator measurableSet_closedBall,setIntegral_const,smul_eq_mul]
  unfold W
  rw [volume_velocity_ball _ (by positivity),blurCharge]
  ring

end Frozen
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
