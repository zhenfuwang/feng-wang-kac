import FengWangKac.BoltzmannScorePowerPoint
import FengWangKac.BoltzmannScorePowerSample

/-! # Integrating the short arc bound before the orientation average -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace ScorePower
open Appendix.ClassicalUpgrade hiding sample
open Fisher Fisher.LocalCap Appendix.Regularized Appendix.Regularized.Transport
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x y z ξ ζ h : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i j k : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {X Y H N Z G E Q p q θ c₀ A₀ R₀ L₀ : ℝ}
variable {J J' : Spin} {V W : Frame} {e e' σ : Direction}
variable {F : Spin → ℝ} {ψ : ℝ → ℝ} {P₀ : ℝ → Spin → ℝ}
open LocalMass.Interior.Bootstrap.Flow

def fee (k : ℕ) (f : Velocity → ℝ) (x : Velocity) (r : ℝ) (J : Spin) :=
  if ‖partner x J‖ ≤ 4 then densityWeight k f x * bill f x r J else 0

theorem fee_nn (hf : PositiveDensity f) (k : ℕ) (x : Velocity) (r : ℝ) (J : Spin) :
    0 ≤ fee k f x r J := by
  unfold fee
  split
  · exact mul_nonneg (densityWeight_pos hf _ _).le (bill_nn _ _ _ _)
  exact le_rfl

theorem angular_range (hr : 0 < r) (hc : r * bracket x ≤ 1/32) : r ≤ π/2 := by
  linarith only [le_mul_of_one_le_right hr.le (bracket_ge_one x),hc,Real.two_le_pi]

theorem fee_total (hf : LogSlice f c C a A L) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hγ : VerySoft γ) (hm : 0 < m) (hl : Floor f m)
    (hr : 0 < r) (hc : r * bracket x ≤ 1/32)
    (hi : Integrable (Function.uncurry (diffusion (k+5) γ f x)) (Spatial.angular b)) :
    Expected (spinLaw 0) (fee k f x r) (4/m * (enlarge k *
      (hour (k+5) b γ f x / (l*r^(-1-ν₀))) + densityWeight k f x * (r*(9*Fisher.information f)))) := by
  let P (z : ℝ × Spin) :=
    if ‖partner x z.2‖ ≤ 4 then densityWeight k f x * defect f x z.1 z.2 else 0
  have hj := angular_range hr hc
  have hd := (restricted hf.density hb hr hj hi).scale (enlarge_pos k).le
  have he := (error_total hf x hr hj).scale (densityWeight_pos hf.density k x).le
  have hq := (hd.add he).scale (by positivity : (0:ℝ) ≤ 4/m)
  have hm' : Measurable P := by
    have hp : Continuous (fun z : ℝ × Spin => partner x z.2) := by fun_prop
    exact Measurable.ite (measurableSet_le hp.norm.measurable measurable_const)
      ((defect_cont hf x).measurable.const_mul _) measurable_const
  have hn (z : ℝ × Spin) : 0 ≤ P z := by
    unfold P
    split
    · exact mul_nonneg (densityWeight_pos hf.density _ _).le (sq_nonneg _)
    exact le_rfl
  have ha : ∀ᵐ z ∂window r, P z ≤ 4/m * (enlarge k * diffusion (k+5) γ f x z.1 z.2 +
      densityWeight k f x * error f x z.1 z.2) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
        (ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := r))),
      Measure.quasiMeasurePreserving_snd.ae (spinLaw_pos 0)] with z hs hz
    unfold P
    split
    · rename_i hJ
      exact point hf.density hγ hm hl hJ hz (displacement hJ hs.1.le
        ((mul_le_mul_of_nonneg_right hs.2 (bracket_pos x).le).trans hc)) k
    exact mul_nonneg (by positivity) (add_nonneg
      (mul_nonneg (enlarge_pos _).le (diffusion_nonneg _ hf.density _ _ _ _))
      (mul_nonneg (densityWeight_pos hf.density _ _).le (error_nn hf.density _ _ _)))
  have hh := hq.mono_ae hm' (ae_of_all _ hn) ha
  have heq : fee k f x r = (fun J => ∫ s in Ioc 0 r, P (s,J)) := by
    funext J
    by_cases h : ‖partner x J‖ ≤ 4 <;> simp [fee,P,h,bill,integral_const_mul]
  rw [heq]
  exact ⟨hh.integrable.integral_prod_right,
    (integral_prod_symm _ hh.integrable).symm.trans_le hh.le⟩

theorem response_total (hf : PositiveDensity f) (hT : 0 < T)
    (hi : Integrable (Function.uncurry (received k ν₀ T f x)) region) (r : ℝ) :
    Expected (spinLaw 0) (response k ν₀ T f x r) (aggregate k ν₀ T f x) := by
  unfold region at hi
  have hm' : (volume.restrict (Ioc (r/2) r)).prod (spinLaw 0) ≤ region := by
    unfold region
    apply Measure.le_iff.mpr
    intro U hU
    rw [Measure.prod_apply hU,Measure.prod_apply hU]
    exact lintegral_mono' Measure.restrict_le_self le_rfl
  have hj := hi.mono_measure hm'
  exact ⟨hj.integral_prod_right,(integral_prod_symm _ hj).symm.trans_le
    (integral_mono_measure hm' (ae_of_all _ fun _ => received_nn hf hT _ _ _ _ _) hi)⟩

end ScorePower
end FengWangKac.Boltzmann.Continuation.Viscosity
