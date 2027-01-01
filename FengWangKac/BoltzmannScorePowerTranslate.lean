import FengWangKac.BoltzmannScorePowerReturn

/-! # The cost of all outgoing directions at a fixed image velocity -/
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

def cost (k : ℕ) (ν₀ T : ℝ) (f : Velocity → ℝ) (x : Velocity) (s : ℝ) (J : Spin) :=
  if ‖partner x J‖ ≤ 5 then invoice k ν₀ T f x s else 0

def received (k : ℕ) (ν₀ T : ℝ) (f : Velocity → ℝ) (x : Velocity) (s : ℝ) (J : Spin) :=
  cost k ν₀ T f (x+kick s J) s J

theorem cost_meas (hf : LogSlice f c C a A L) (k : ℕ) (ν₀ T : ℝ) :
    Measurable (fun p : Velocity × ℝ × Spin => cost k ν₀ T f p.1 p.2.1 p.2.2) := by
  have mp : Measurable (fun p : Velocity × ℝ × Spin => (p.1,p.2.1)) :=
    measurable_fst.prodMk measurable_snd.fst
  have hi := (invoice_meas hf k ν₀ T).comp mp
  simp only [Function.comp_def,Function.uncurry_def] at hi
  have hc : Continuous (fun p : Velocity × ℝ × Spin => partner p.1 p.2.2) := by fun_prop
  unfold cost
  exact Measurable.ite (measurableSet_le hc.norm.measurable measurable_const) hi measurable_const

theorem cost_nn (hf : PositiveDensity f) (hT : 0 < T) (k : ℕ) (ν₀ : ℝ)
    (x : Velocity) (s : ℝ) (J : Spin) : 0 ≤ cost k ν₀ T f x s J := by
  rw [cost]
  split
  · exact invoice_nn hf hT _ _ _ _
  exact le_rfl

def region := (volume : Measure ℝ).prod (spinLaw 0)

def size : ℝ := (π*4/3)*5^3

theorem size_pos : 0 < size := by unfold size; positivity

theorem cost_total (hf : LogSlice f c C a A L) (hT : 0 < T) (k : ℕ) (ν₀ : ℝ)
    (x : Velocity) :
    Expected region (Function.uncurry (cost k ν₀ T f x)) (size * target k ν₀ f x) := by
  have mp : Measurable (fun p : ℝ × Spin => (x,p)) := measurable_const.prodMk measurable_id
  have hm := (cost_meas hf k ν₀ T).comp mp
  simp only [Function.comp_def] at hm
  unfold region
  simp only [Function.uncurry_def]
  refine Temporal.joint hm (fun _ => cost_nn hf.density hT _ _ _ _ _)
    ((invoice_expected hf.density hT k ν₀ x).scale size_pos.le) (ae_of_all _ fun t => ?_)
  let B := closedBall (0:Velocity) 5
  let a := invoice k ν₀ T f x t
  have h : Expected volume (B.indicator fun _ => a) (size*a) := by
    refine ⟨(integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator measurableSet_closedBall,?_⟩
    rw [integral_indicator measurableSet_closedBall,setIntegral_const,smul_eq_mul,
      volume_velocity_ball _ (by norm_num : (0:ℝ) ≤ 5)]
    exact le_rfl
  have hi := Raw.partner_value h (measurable_const.indicator measurableSet_closedBall) x
  simpa only [cost,Function.uncurry_def,indicator,B,mem_closedBall,dist_zero_right,a] using hi

end ScorePower
end FengWangKac.Boltzmann.Continuation.Viscosity
